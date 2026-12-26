import json

with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/f0_sweep_it3_raw.json") as f:
    d = json.load(f)

print(f"MERGED_0530={d['merged_since_0530_count']} MERGED_0649={d['merged_since_0649_count']} OPEN={d['open_prs_count']}")
print("\n=== FRESH EVENTS (>=06:45Z) ===")
for x in d["actionable_or_watched"]:
    if x["fresh_events"]:
        print(f"PR: {x['repo']}#{x['number']} | rd={x['reviewDecision']} m={x['mergeable']} ms={x['mergeStateStatus']} unres={x['unresolved_threads']} draft={x['isDraft']} | {x['title'][:70]}")
        for e in x["fresh_events"]:
            print(f"  [{e['type']}] {e['at']} by {e['author']} state={e.get('state')} path={e.get('path')} line={e.get('line')} | {e['snippet'].replace(chr(10), ' ')[:140]}")

print("\n=== CONFLICTING OPEN PRs ===")
for x in d["actionable_or_watched"]:
    if x["mergeable"] == "CONFLICTING":
        print(f"CONFLICT: {x['repo']}#{x['number']} | rd={x['reviewDecision']} unres={x['unresolved_threads']} fresh={len(x['fresh_events'])} | {x['title'][:70]}")

print("\n=== OVERDUE-DATA OPEN PRs ===")
for x in d["actionable_or_watched"]:
    if "overdue-data" in x["repo"]:
        print(f"OVERDUE: {x['repo']}#{x['number']} | rd={x['reviewDecision']} m={x['mergeable']} ms={x['mergeStateStatus']} unres={x['unresolved_threads']} fresh={len(x['fresh_events'])}")

print("\n=== ALL CHANGES_REQUESTED OPEN PRs ===")
cr = [x for x in d["actionable_or_watched"] if x["reviewDecision"] == "CHANGES_REQUESTED"]
print(f"TOTAL CHANGES_REQUESTED={len(cr)}")
for x in cr:
    print(f"  CR: {x['repo']}#{x['number']} | m={x['mergeable']} ms={x['mergeStateStatus']} unres={x['unresolved_threads']} fresh={len(x['fresh_events'])} | {x['title'][:65]}")
