import json
import subprocess

with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/f0_sweep_it3_raw.json") as f:
    d = json.load(f)

fresh_cr = [x for x in d["actionable_or_watched"] if any(e["type"] == "review" and e.get("state") == "CHANGES_REQUESTED" for e in x["fresh_events"])]
print("=== ITEMS 17-22 ===")
for idx in range(16, min(22, len(fresh_cr))):
    x = fresh_cr[idx]
    r = [e for e in x["fresh_events"] if e["type"] == "review" and e.get("state") == "CHANGES_REQUESTED"][-1]
    print(f"{idx+1}. {x['repo']}#{x['number']} | m={x['mergeable']} | {r['snippet'].replace(chr(10),' ')[:160]}")

targets = [
    ("Foundation-0/bayt-al-hikma", 28),
    ("Foundation-0/physics0", 18),
    ("Foundation-0/fractals", 54),
    ("Foundation-0/verge", 15),
    ("Foundation-0/exoplanets-frontier", 6),
    ("Foundation-0/math0", 96),
    ("Foundation-0/formal-claims-audit", 19),
    ("Foundation-0/rism-anon", 9),
]

for repo, num in targets:
    p = subprocess.run(
        ["gh", "pr", "view", str(num), "-R", repo, "--json", "headRefName,headRefOid,mergeable,reviews,comments"],
        capture_output=True, text=True
    )
    info = json.loads(p.stdout)
    print(f"\n--- {repo}#{num} (branch={info['headRefName']} head={info['headRefOid'][:8]} mergeable={info['mergeable']}) ---")
    revs = info.get("reviews", [])[-2:]
    for r in revs:
        print(f"  REV {r['submittedAt']} {r['author']['login']} [{r['state']}]: {r['body']}")
    coms = info.get("comments", [])[-2:]
    for c in coms:
        print(f"  COM {c['createdAt']} {c['author']['login']}: {c['body'][:300]}")
