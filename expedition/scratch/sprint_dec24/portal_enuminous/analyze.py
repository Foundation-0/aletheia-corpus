import json, glob, os, collections
RAW="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/raw"
repos=json.load(open(RAW+"/repos.json"))
details={}
for p in glob.glob(RAW+"/repo_*.json"):
    d=json.load(open(p)); details[d["name"]]=d
print("repos:",len(repos),"details:",len(details))
print("tree errors:",[(k,v.get("top_level_tree_error")) for k,v in details.items() if v.get("top_level_tree_error")][:5])
print("licenses:",collections.Counter(str(d["license"]) for d in details.values()))
print("branches total:",sum(len(d["branches"]) for d in details.values()), "non-default:",sum(len(d["non_default_branches"]) for d in details.values()))
print("open PRs:",sum(len(d["open_prs"]) for d in details.values()),"open issues:",sum(len(d["open_issues"]) for d in details.values()))
print("langs:",collections.Counter(d["language"] for d in details.values()).most_common(15))
print("\n=== ZOO name/desc/branch/tree ===")
for d in details.values():
    blob=(d["name"]+" "+(d["description"] or "")+" "+" ".join(d["branches"])+" "+" ".join(t["path"] for t in d["top_level_tree"])).lower()
    if "zoo" in blob:
        print(d["name"],"|",d["description"],"|",d["default_branch"],"|",d["license"],"| branches",len(d["branches"]))
print("\n=== audit/review/critique/bench/eval/verif/judge in name/desc ===")
for d in details.values():
    blob=(d["name"]+" "+(d["description"] or "")).lower()
    if any(w in blob for w in ["audit","review","critique","bench","zoo","eval","verif","judge","grader"]):
        print(d["name"],"|",d["description"])
