import json, glob
RAW="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/raw"
for p in sorted(glob.glob(RAW+"/tree_*.json")):
    d=json.load(open(p))
    name=p.split("tree_")[1][:-5]
    print("###",name,"truncated",d.get("truncated"))
    for t in d.get("tree",[]):
        print("  ",t["path"])
