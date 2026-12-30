import json, os
base = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium"
m = json.load(open(os.path.join(base, "pr101_meta.json")))
for k in ["title","author","state","baseRefName","baseRefOid","headRefName","headRefOid","createdAt","updatedAt","mergedAt","url","isDraft","additions","deletions","changedFiles","mergeable","labels","reviewDecision"]:
    print(f"{k}: {m.get(k)}")
print("\n=== BODY ===\n")
print(m.get("body"))
print("\n=== COMMENTS ===", len(m.get("comments",[])))
for c in m.get("comments",[]):
    print("---", c.get("createdAt"), c.get("author",{}).get("login"))
    print(c.get("body"))
print("\n=== REVIEWS ===", len(m.get("reviews",[])))
for r in m.get("reviews",[]):
    print("---", r.get("submittedAt"), r.get("author",{}).get("login"), r.get("state"))
    print(r.get("body"))
print("\n=== FILES ===", len(m.get("files",[])))
for f in m.get("files",[]):
    print(f.get('status','?'), f['additions'], f['deletions'], f['changes'], f['filename'])
print("\n=== COMMITS ===", len(m.get("commits",[])))
for c in m.get("commits",[]):
    print(c['oid'][:12], c['messageHeadline'])
print("\n=== OPEN PRs ===")
op = json.load(open(os.path.join(base,"open_prs.json")))
for p in op:
    print(p['number'], p['title'], p['headRefName'], '->', p['baseRefName'], p['headRefOid'][:12], p['author']['login'], p['updatedAt'])
print("\n=== BRANCHES ===")
br = json.load(open(os.path.join(base,"branches.json")))
for b in br:
    print(b['name'], b['commit']['sha'][:12])
