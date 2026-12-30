import json, collections
OUT="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/peer_pr_excavation/raw"
for tag in ["continuum_101","continuum_102","continuum_103","continuum_104","gravity_41","physics0_25"]:
    cr=json.load(open(f"{OUT}/{tag}_check_runs.json"))
    runs=cr.get("check_runs",[]) if isinstance(cr,dict) else []
    c=collections.Counter(f"{r.get('status')}:{r.get('conclusion')}" for r in runs)
    print(tag, "total",cr.get("total_count") if isinstance(cr,dict) else len(runs), dict(c))
