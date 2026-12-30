import json
for tag in ["continuum_102","continuum_104","continuum_103","continuum_101","gravity_41","physics0_25"]:
    pr=json.load(open(tag+"_pr.json")); files=json.load(open(tag+"_files.json")); commits=json.load(open(tag+"_commits.json"))
    print("="*80); print(tag, "HEAD", pr["head"]["sha"], "draft", pr["draft"], "base", pr["base"]["sha"], "created", pr["created_at"], "updated", pr["updated_at"])
    print("BODY:", pr["body"])
    print("COMMITS:")
    for c in commits: print(" ", c["sha"][:12], c["commit"]["author"]["date"], c["commit"]["message"].split("\n")[0])
    print("FILES:")
    for f in files: print(" ", f["status"], f["filename"], "+", f["additions"], "-", f["deletions"], "changes", f["changes"])
