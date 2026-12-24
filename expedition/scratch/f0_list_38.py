import json

with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/f0_sweep_it3_raw.json") as f:
    d = json.load(f)

merged_set = {f"{p['repo']}#{p['number']}" for p in d["merged_since_0649"]}
for target in ["Foundation-0/bayt-al-hikma#28", "Foundation-0/aletheia#150", "Foundation-0/overdue-data#9", "Foundation-0/overdue-data#10", "Foundation-0/overdue-data#12"]:
    print(f"CHECK_B1: {target} merged_since_0649={target in merged_set}")

print("\n=== ALL 38 FRESH CHANGES_REQUESTED (>=06:45Z) ===")
i = 0
for x in d["actionable_or_watched"]:
    revs = [e for e in x["fresh_events"] if e["type"] == "review" and e.get("state") == "CHANGES_REQUESTED"]
    if not revs:
        continue
    i += 1
    r = revs[-1]
    snip = r["snippet"].replace("\n", " ")[:180]
    print(f"{i:2d}. {x['repo']}#{x['number']} | m={x['mergeable']} unres={x['unresolved_threads']} | {r['at']} | {snip}")
