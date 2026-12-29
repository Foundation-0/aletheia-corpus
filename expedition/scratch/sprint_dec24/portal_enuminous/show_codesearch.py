import json
d=json.load(open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/raw/code_search_zoo.json"))
print("total",d.get("total_count"))
for x in d.get("items",[])[:100]:
    print(x["repository"]["name"],"|",x["path"],"|",x["html_url"])
