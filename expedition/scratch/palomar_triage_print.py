import json

with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/palomar_live_diff.json", "r", encoding="utf-8") as f:
    diff = json.load(f)

print("Live meta:", json.dumps(diff["live_meta"], indent=2))
print("Browse meta:", json.dumps(diff["browse_meta"], indent=2))
if diff["new_certs"]:
    print("Sample entry keys:", list(diff["new_certs"][0].keys()))

print("\n=== NEW CERTS (31) ===")
for c in diff["new_certs"]:
    src = c.get("source") or {}
    repo = src.get("repo") or src.get("repository") or c.get("repo_url")
    ver = c.get("verification") or {}
    trust = c.get("trust") or ver.get("trust_level") or c.get("trust_level")
    cats = c.get("categories") or {}
    arxiv = cats.get("arxiv") or c.get("arxiv") or []
    msc = cats.get("msc2020") or c.get("msc2020") or []
    tc = ver.get("lean_toolchain") or c.get("lean_toolchain")
    pub = c.get("published_at") or c.get("date")
    print(f"{c['id']} | repo={repo} | trust={trust} | tc={tc} | arxiv={arxiv} | msc={msc}")
    print(f"  title: {c.get('title')}")
    print(f"  abstract: {(c.get('abstract') or '')[:220]}")

print("\n=== UPDATED VERSIONS (4) ===")
for u in diff["updated_versions"]:
    c = u["entry"]
    src = c.get("source") or {}
    repo = src.get("repo") or src.get("repository") or c.get("repo_url")
    print(f"{c['id']} v{u['prev_v']}->v{c.get('version')} | repo={repo} | title={c.get('title')}")
