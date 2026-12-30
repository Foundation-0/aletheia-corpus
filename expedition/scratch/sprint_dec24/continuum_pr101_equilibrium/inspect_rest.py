import json, os
base = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium"
m = json.load(open(os.path.join(base, "pr101_meta.json")))
print("=== FILES ===", len(m.get("files",[])))
for f in m.get("files",[]):
    print(json.dumps(f))
print("\n=== COMMITS ===", len(m.get("commits",[])))
for c in m.get("commits",[]):
    print(c['oid'][:12], c['messageHeadline'])
print("\n=== OPEN PRs ===")
op = json.load(open(os.path.join(base,"open_prs.json")))
for p in op:
    print(p['number'], p['title'], p['headRefName'], '->', p['baseRefName'], p['headRefOid'][:12], p['author']['login'], p['updatedAt'])
print("\n=== BRANCHES ===", len(json.load(open(os.path.join(base,"branches.json")))))
for b in json.load(open(os.path.join(base,"branches.json"))):
    print(b['name'], b['commit']['sha'][:12])
