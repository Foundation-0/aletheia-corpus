import json, glob
RAW="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/raw"
g=json.load(open(RAW+"/gists.json"))
print("=== GISTS ===")
for x in g:
    print(x["id"],x.get("description"),list(x.get("files",{}).keys()),x["html_url"])
print("=== ZOO REPOS TOP TREES ===")
for p in sorted(glob.glob(RAW+"/repo_*.json")):
    d=json.load(open(p))
    if "zoo" in d["name"].lower():
        print("###",d["name"],"license",d["license"],"default",d["default_branch"],"branches",d["branches"],"openPRs",len(d["open_prs"]),"pushed",d["pushed_at"],"lang",d["language"])
        print("  ",[t["path"] for t in d["top_level_tree"]])
