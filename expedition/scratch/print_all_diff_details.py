import json

with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/palomar_live_diff.json", "r", encoding="utf-8") as f:
    diff = json.load(f)

selected = {
    "PALOMAR-2026-12-15-000030",
    "PALOMAR-2026-12-15-000037",
    "PALOMAR-2026-12-15-000019",
    "PALOMAR-2026-12-15-000017",
    "PALOMAR-2026-12-15-000034",
}

print("=== SELECTED 5 FROM DIFF ===")
for c in diff["new_certs"]:
    if c["id"] in selected:
        cls = c.get("classification", {})
        print(
            f"{c['id']} | repo={c.get('source', {}).get('repository')} | "
            f"pub={c.get('published_at')} | trust={c.get('trust', {}).get('level')} | "
            f"arxiv={cls.get('arxiv')} | msc2020={cls.get('msc2020')}"
        )

print("\n=== UPDATED 4 FROM DIFF ===")
for item in diff["updated_versions"]:
    c = item["entry"]
    cls = c.get("classification", {})
    print(
        f"prev_v={item['prev_v']} -> v{c['version']} | {c['id']} | "
        f"repo={c.get('source', {}).get('repository')} | pub={c.get('published_at')} | "
        f"trust={c.get('trust', {}).get('level')} | arxiv={cls.get('arxiv')} | msc2020={cls.get('msc2020')} | "
        f"title={c.get('title')!r}"
    )

print("\n=== ALL 31 NEW CERTS COMPACT ===")
for c in diff["new_certs"]:
    cls = c.get("classification", {})
    print(
        f"{c['id']} | v{c['version']} | {c.get('published_at', '')[:10]} | "
        f"{c.get('source', {}).get('repository')} | {c.get('trust', {}).get('level')} | "
        f"arxiv={cls.get('arxiv')} | {c.get('title')}"
    )
