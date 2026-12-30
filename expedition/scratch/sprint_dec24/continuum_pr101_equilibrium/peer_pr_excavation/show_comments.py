import json, os
OUT="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/peer_pr_excavation/raw"
for tag in ["continuum_101","continuum_102","continuum_103","continuum_104","gravity_41","physics0_25"]:
    print("="*80); print(tag)
    cr=json.load(open(f"{OUT}/{tag}_check_runs.json"))
    runs=cr.get("check_runs",[]) if isinstance(cr,dict) else []
    print("CHECK RUNS:", len(runs))
    for r in runs:
        print("  ", r.get("name"), r.get("status"), r.get("conclusion"), r.get("html_url"))
        for o in r.get("output",{}).get("annotations",[]) or []:
            print("    annotation:", o.get("message","")[:200])
    ic=json.load(open(f"{OUT}/{tag}_issue_comments.json"))
    print("ISSUE COMMENTS:", len(ic))
    for c in ic:
        print("-"*60)
        print(c["user"]["login"], c["created_at"], c["updated_at"], "id", c["id"])
        print(c["body"])
    rc=json.load(open(f"{OUT}/{tag}_review_comments.json"))
    print("REVIEW COMMENTS:", len(rc))
    for c in rc:
        print("-"*60)
        print(c["user"]["login"], c["created_at"], c["path"], c.get("line"))
        print(c["body"])
