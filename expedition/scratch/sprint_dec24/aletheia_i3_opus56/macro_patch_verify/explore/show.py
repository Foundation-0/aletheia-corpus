import json,sys
for f in sys.argv[1:]:
    rows=[json.loads(l) for l in open(f)]
    print(f,len(rows)-1,"claims;",rows[-1])
    for r in rows[:-1]:
        ts=[(t["status"],"".join(t["premises"])[:150]) for t in r.get("telescopes",[])]
        print("  ",r["name"],"P" if r["private"] else "",r["line"],r["status"],r.get("error","")[:200],r.get("axioms"),ts)
