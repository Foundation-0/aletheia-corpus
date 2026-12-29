import json, glob, re
RAW="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/raw"
print("=== OPEN PRs ===")
for p in sorted(glob.glob(RAW+"/repo_*.json")):
    d=json.load(open(p))
    for pr in d["open_prs"]:
        print(d["name"],"| #",pr["number"],"|",pr["title"],"|",pr["head"],"->",pr["base"],"|",pr["url"])
print("=== OPEN ISSUES ===")
for p in sorted(glob.glob(RAW+"/repo_*.json")):
    d=json.load(open(p))
    for i in d["open_issues"]:
        print(d["name"],"| #",i["number"],"|",i["title"],"|",i["url"])
print("=== EXTERNAL LINKS in zoo_files ===")
links=set()
for p in glob.glob(RAW+"/zoo_files/**/*",recursive=True):
    try: t=open(p,errors="ignore").read()
    except: continue
    for m in re.findall(r'https?://(?:huggingface\.co|hf\.co|x\.com|twitter\.com|github\.com/orgs/[^\s\)\]>]+|arxiv\.org/[^\s\)\]>]+)',t):
        links.add((m,p.split('/zoo_files/')[1]))
for l in sorted(links)[:60]: print(l)
