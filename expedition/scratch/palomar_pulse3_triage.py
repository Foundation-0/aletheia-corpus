import json

with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/palomar_live_diff.json", "r", encoding="utf-8") as f:
    diff = json.load(f)

print(f"last_rev={diff['last_rev']} -> live_rev={diff['live_meta']['revision']}")
print(f"totals={diff['live_meta']['totals']}")
print(f"new_certs={diff['new_certs_count']}, updated_versions={diff['updated_versions_count']}")

for idx, c in enumerate(diff["new_certs"], 1):
    src = c.get("source") or {}
    repo = src.get("repo") or src.get("repository") or ""
    commit = src.get("commit") or ""
    lic = src.get("license") or ""
    form = c.get("formalization") or {}
    tc = form.get("lean_toolchain") or form.get("toolchain") or ""
    kernels = form.get("kernels") or []
    cls = c.get("classification") or {}
    arxiv = cls.get("arxiv") or []
    msc = cls.get("msc2020") or []
    trust = (c.get("trust") or {}).get("level")
    print(f"\n[{idx:02d}] {c['id']} v{c.get('version')} | pub={c.get('published_at')} | trust={trust}")
    print(f"  repo={repo} @ {commit[:12]} | lic={lic} | tc={tc} | kernels={kernels}")
    print(f"  arxiv={arxiv} | msc={msc}")
    print(f"  title: {c.get('title')}")
    print(f"  abstract: {c.get('abstract')}")

for u in diff["updated_versions"]:
    c = u["entry"]
    src = c.get("source") or {}
    form = c.get("formalization") or {}
    print(f"\n[UPD] {c['id']} v{u['prev_v']}->v{c.get('version')} | repo={src.get('repo')} | tc={form.get('lean_toolchain')}")
    print(f"  title: {c.get('title')}")
    print(f"  abstract: {c.get('abstract')}")
