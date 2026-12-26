import json

with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/palomar_live_diff.json", "r", encoding="utf-8") as f:
    diff = json.load(f)

for i, c in enumerate(diff["new_certs"], 1):
    cls = c.get("classification") or {}
    frm = c.get("formalization") or {}
    src = c.get("source") or {}
    tr = c.get("trust") or {}
    print(f"[{i:02d}] {c['id']} v{c['version']} pub={c.get('published_at')}")
    print(f"     title={c.get('title')}")
    print(f"     repo={src.get('repo')} commit={src.get('commit')} license={src.get('license')}")
    print(f"     trust={tr.get('level')} lean={frm.get('lean_toolchain')} kernels={frm.get('kernels')} arxiv={cls.get('arxiv')} msc={cls.get('msc2020')}")
    print(f"     abstract={c.get('abstract')}")
    print()
