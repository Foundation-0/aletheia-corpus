import json
d=json.load(open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/pr102_snapshot/pr102_meta.json"))
print("snapshot head:", d["head"]["sha"], "updated:", d["updated_at"], "commits:", len(d.get("commits",[])))
for c in d.get("commits",[]): print(" ", c["sha"][:12], c["commit"]["message"].split("\n")[0])
