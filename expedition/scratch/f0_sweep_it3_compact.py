import json

with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/f0_sweep_it3_raw.json") as f:
    d = json.load(f)

print("=== OVERDUE-DATA ===")
for x in d["actionable_or_watched"]:
    if "overdue-data" in x["repo"]:
        print(f"  {x['repo']}#{x['number']} rd={x['reviewDecision']} m={x['mergeable']} ms={x['mergeStateStatus']} unres={x['unresolved_threads']} fresh={len(x['fresh_events'])}")
        for e in x["fresh_events"]:
            print(f"    [{e['type']}] {e['at']} {e['author']} {e.get('state')} | {e['snippet'].replace(chr(10),' ')[:120]}")

print("\n=== FRESH CHANGES_REQUESTED (>=06:45Z) ===")
fresh_cr = []
fresh_other = []
for x in d["actionable_or_watched"]:
    if not x["fresh_events"]:
        continue
    revs = [e for e in x["fresh_events"] if e["type"] == "review"]
    has_cr = any(e.get("state") == "CHANGES_REQUESTED" for e in revs)
    if has_cr:
        fresh_cr.append(x)
    else:
        fresh_other.append(x)

print(f"Count fresh CHANGES_REQUESTED: {len(fresh_cr)}")
for x in fresh_cr:
    revs = [e for e in x["fresh_events"] if e["type"] == "review" and e.get("state") == "CHANGES_REQUESTED"]
    inlines = [e for e in x["fresh_events"] if e["type"] == "inline"]
    print(f"  {x['repo']}#{x['number']} | m={x['mergeable']} ms={x['mergeStateStatus']} unres={x['unresolved_threads']} inlines={len(inlines)} | {x['title'][:65]}")
    for r in revs:
        print(f"    REV {r['at']} {r['author']}: {r['snippet'].replace(chr(10),' ')[:160]}")

print(f"\n=== FRESH OTHER (>=06:45Z, count={len(fresh_other)}) ===")
for x in fresh_other:
    states = [(e['type'], e['author'], e.get('state'), e['at']) for e in x['fresh_events']]
    print(f"  {x['repo']}#{x['number']} rd={x['reviewDecision']} m={x['mergeable']} unres={x['unresolved_threads']} | {states[:3]}")

print("\n=== ALL CONFLICTING OPEN PRs ===")
for x in d["actionable_or_watched"]:
    if x["mergeable"] == "CONFLICTING":
        print(f"  {x['repo']}#{x['number']} rd={x['reviewDecision']} unres={x['unresolved_threads']} fresh={len(x['fresh_events'])} | {x['title'][:65]}")
