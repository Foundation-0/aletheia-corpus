import json, subprocess, sys
def gh(*a):
    r = subprocess.run(["gh","api",*a], capture_output=True, text=True)
    return r.returncode, r.stdout, r.stderr
items = json.load(open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/merged_four.json"))
out=[]
for e in items:
    repo,slug,sha,pr = e["repo"],e["slug"],e["sha"],e["pr"]
    tag="preserve/ground0/"+slug
    r={"slug":slug,"repo":repo,"sha":sha,"pr":pr}
    rc,o,_=gh(f"repos/{repo}"); r["public"]= (rc==0 and json.loads(o)["private"] is False)
    rc,o,_=gh(f"repos/{repo}/git/ref/tags/{tag}")
    if rc==0:
        ref=json.loads(o); r["ref_type"]=ref["object"]["type"]
        if ref["object"]["type"]=="tag":
            rc2,o2,_=gh(f"repos/{repo}/git/tags/{ref['object']['sha']}")
            t=json.loads(o2); r["annotated"]=True; r["tag_target"]=t["object"]["sha"]
            r["tagger"]=t["tagger"]
        else:
            r["annotated"]=False; r["tag_target"]=ref["object"]["sha"]
        r["tag_ok"]= r["tag_target"]==sha
    else: r["tag_ok"]=False; r["tag_err"]=o[:120]
    rc,o,_=gh(f"repos/{repo}/issues/{pr}/labels")
    r["labels"]=[x["name"] for x in json.loads(o)] if rc==0 else []
    r["label_ok"]="preservation-critical" in r["labels"]
    rc,o,_=gh(f"repos/{repo}/commits/{sha}/comments?per_page=100")
    cs=json.loads(o) if rc==0 else []
    anch=[c for c in cs if "PRESERVATION ANCHOR" in (c.get("body") or "") and "Foundation-0/ground0" in (c.get("body") or "")]
    r["anchor_comments"]=len(anch); r["comment_ok"]=len(anch)>0
    rc,o,_=gh(f"repos/{repo}/commits/{sha}")
    if rc==0:
        c=json.loads(o)["commit"]
        r["author"]=c["author"]; r["committer"]=c["committer"]
        r["dates_match"]= c["author"]["date"]==e["author_date_utc"] and c["committer"]["date"]==e["committer_date_utc"]
    out.append(r); print(json.dumps(r),flush=True)
json.dump(out,open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/anchors4.json","w"),indent=1)
ok=all(r.get("tag_ok") and r.get("annotated") and r.get("label_ok") and r.get("comment_ok") and r.get("public") and r.get("dates_match") for r in out)
print("FOUR_ANCHORS_OK" if ok else "FOUR_ANCHOR_GAPS",flush=True)
