import json, glob
D="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous"
RAW=D+"/raw"
repos=json.load(open(RAW+"/repos.json"))
names={r["name"] for r in repos}
files=glob.glob(RAW+"/repo_*.json")
map_txt=open(D+"/ENUMINOUS_PORTFOLIO_MAP.md").read()
full_txt=open(D+"/ENUMINOUS_ALL_197_REPOS.md").read()
missing_map=sorted(n for n in names if n not in map_txt)
missing_full=sorted(n for n in names if "`"+n+"`" not in full_txt)
print("repos.json:",len(repos),"repo_*.json:",len(files),"zoo_files:",len(glob.glob(RAW+"/zoo_files/**/*",recursive=True)))
print("map lines:",map_txt.count("\n"),"missing from map:",missing_map)
print("missing from full table:",missing_full)
print("PR total:",sum(len(json.load(open(p))["open_prs"]) for p in files))
print("branch total:",sum(len(json.load(open(p))["branches"]) for p in files))
