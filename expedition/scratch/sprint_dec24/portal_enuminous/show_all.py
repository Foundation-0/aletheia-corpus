import json, glob
RAW="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/raw"
details=[]
for p in glob.glob(RAW+"/repo_*.json"):
    details.append(json.load(open(p)))
details.sort(key=lambda d:d["name"].lower())
for d in details:
    print(f"{d['name']} | lic={d['license']} | br={len(d['branches'])}({','.join(d['non_default_branches'][:2])}) | PR={len(d['open_prs'])} | iss={len(d['open_issues'])} | lang={d['language']} | pushed={d['pushed_at'][:10]} | desc={d['description']}")
