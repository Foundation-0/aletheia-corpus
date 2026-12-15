import json
import os

with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/palomar_live_diff.json", "r", encoding="utf-8") as f:
    diff = json.load(f)

print("=== UPDATED VERSIONS ABSTRACTS ===")
for item in diff["updated_versions"]:
    e = item["entry"]
    print(f"\n-- {e['id']} v{item['prev_v']}->v{e['version']} ({e['source']['repository']}) --")
    print(e.get("abstract", ""))

print("\n=== K-11b RECEIPT SUMMARY ===")
receipts = [
    "RoaminS__qec-grassl-bounds-lean4.json",
    "lixiviant-ai__palomar-sharp-concentration-tails.json",
    "ianchan16384-ship-it__PalomarLeanKrzyz.json",
    "Wangzhonghan311__reinhardt16.json",
    "alexodas__TruncatedSieveFlux.json",
]
base = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_receipts"
for fn in receipts:
    p = os.path.join(base, fn)
    with open(p, "r", encoding="utf-8") as f:
        d = json.load(f)
    print(f"\n-- {fn} -- keys={list(d.keys())}")
    repo_meta = d.get("repo", d.get("repository", {}))
    sop9 = d.get("sop9", {})
    sop10 = d.get("sop10", {})
    print("  repo_meta keys:", list(repo_meta.keys()) if isinstance(repo_meta, dict) else repo_meta)
    print("  sop9:", json.dumps(sop9)[:300])
    print("  sop10 count:", len(sop10.get("repos", [])) if isinstance(sop10, dict) else sop10)
    if isinstance(d.get("summary"), dict):
        print("  summary:", d["summary"])
