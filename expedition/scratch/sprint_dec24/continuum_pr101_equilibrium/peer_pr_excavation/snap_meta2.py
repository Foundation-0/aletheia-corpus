import json
for p in ["[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/pr102_snapshot/pr102_meta.json",
          "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/pr102_snapshot/pr102_meta_pretty.json"]:
    d=json.load(open(p))
    print(p, list(d.keys())[:20])
    for k in ["headRefOid","number","updatedAt","createdAt","title","commits","files"]:
        if k in d:
            v=d[k]
            print(" ",k, (len(v) if isinstance(v,list) else str(v)[:300]))
