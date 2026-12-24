import json

with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/palomar_live_diff.json", "r", encoding="utf-8") as f:
    diff = json.load(f)
with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/palomar_browse_index_live.json", "r", encoding="utf-8") as f:
    browse = json.load(f)

browse_by_id = {r["id"]: r for r in browse.get("results", [])}

target_ids = [
    "PALOMAR-2026-12-15-000030",
    "PALOMAR-2026-12-15-000037",
    "PALOMAR-2026-12-15-000019",
    "PALOMAR-2026-12-15-000017",
    "PALOMAR-2026-12-15-000034",
]
print("=== SELECTED 5 IN BROWSE ===")
for cid in target_ids:
    r = browse_by_id.get(cid, {})
    print(cid, json.dumps({k: r.get(k) for k in ("version", "repository", "arxiv", "msc2020", "trust", "published_at", "lean_toolchain", "kernels", "axioms")}))

print("\n=== UPDATED 4 IN BROWSE ===")
for item in diff.get("updated_versions", []):
    cid = item["entry"]["id"]
    r = browse_by_id.get(cid, {})
    print(f"prev_v={item['prev_v']}", cid, json.dumps({k: r.get(k) for k in ("version", "repository", "title", "arxiv", "msc2020", "trust", "published_at")}))

print("\n=== ALL 31 NEW IN BROWSE (repo/trust/pub) ===")
for c in diff.get("new_certs", []):
    cid = c["id"]
    r = browse_by_id.get(cid, {})
    print(f"{cid} | v={r.get('version')} | pub={r.get('published_at')} | repo={r.get('repository')} | trust={r.get('trust')} | arxiv={r.get('arxiv')}")
