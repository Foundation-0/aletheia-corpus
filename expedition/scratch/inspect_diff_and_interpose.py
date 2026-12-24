import json

with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/palomar_live_diff.json", "r", encoding="utf-8") as f:
    diff = json.load(f)

print("diff keys:", list(diff.keys()))
print("new_certs[0]:", json.dumps(diff["new_certs"][0], indent=2))
print("updated_versions[0]:", json.dumps(diff["updated_versions"][0], indent=2))

with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/interpose_palomar_inbound2_dec15.json", "r", encoding="utf-8") as f:
    inter = json.load(f)

print("\n=== INTERPOSE EXACT SUMMARY ===")
for item in inter:
    ip = item["interpose"]
    hits = [f"{p['pillar']}({p['score']})" for p in ip["pillar_matrix"] if p["hit"]]
    rag = [r["title"] for r in ip["rag_hits"][:3]]
    print(f"P{item['portal']} {item['cert_id']}: pillars_hit={ip['pillars_hit']} hits={hits} rag_top3={rag}")
