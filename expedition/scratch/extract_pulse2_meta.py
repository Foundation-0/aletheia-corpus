import glob
import json
import os

diff_path = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/palomar_live_diff.json"
with open(diff_path, "r", encoding="utf-8") as f:
    diff = json.load(f)

print("=== LIVE META ===")
print(json.dumps(diff.get("live_meta"), indent=2))
print("=== BROWSE META ===")
print(json.dumps(diff.get("browse_meta"), indent=2))

print("\n=== UPDATED VERSIONS ===")
for item in diff.get("updated_versions", []):
    e = item.get("entry", {})
    print(
        f"prev_v={item.get('prev_v')} -> v={e.get('version')} | "
        f"{e.get('id')} | repo={e.get('repo')} | title={e.get('title')!r} | "
        f"published_at={e.get('published_at')}"
    )

print("\n=== 5 SELECTED ENTRY.JSON DETAILS ===")
base = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/palomar_pulse2_texts"
for sub in sorted(os.listdir(base)):
    ep = os.path.join(base, sub, "entry.json")
    if not os.path.exists(ep):
        continue
    with open(ep, "r", encoding="utf-8") as f:
        e = json.load(f)
    src = e.get("source", {})
    fmt = e.get("formalization", {})
    ver = e.get("verification", {})
    lit = e.get("literature", {})
    print(f"\n-- {sub} --")
    print(f"id={e.get('id')} v={e.get('version')} title={e.get('title')!r}")
    print(f"published_at={e.get('published_at')} trust={e.get('trust')}")
    print(f"repo={src.get('repository')} commit={src.get('commit')} license={src.get('license')}")
    print(f"lean_toolchain={fmt.get('lean_toolchain')} lean_version={fmt.get('lean_version')} mathlib={fmt.get('mathlib_commit')}")
    print(f"kernels={ver.get('kernels')} challenge_sha256={ver.get('challenge_sha256')} axioms={ver.get('axioms')}")
    print(f"msc2020={lit.get('msc2020')} arxiv={lit.get('arxiv')} url={e.get('url')}")

print("\n=== ALL 31 NEW CERTS SUMMARY ===")
for c in diff.get("new_certs", []):
    print(f"{c.get('id')} | v{c.get('version')} | {c.get('repo')} | {c.get('title')!r}")
