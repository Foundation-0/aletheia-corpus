import json
import os

receipts = [
    "RoaminS__qec-grassl-bounds-lean4.json",
    "lixiviant-ai__palomar-sharp-concentration-tails.json",
    "ianchan16384-ship-it__PalomarLeanKrzyz.json",
    "Wangzhonghan311__reinhardt16.json",
    "alexodas__TruncatedSieveFlux.json",
]
base = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_receipts"
for fn in receipts:
    with open(os.path.join(base, fn), "r", encoding="utf-8") as f:
        d = json.load(f)
    sop9 = d.get("sop9", {})
    sop10 = d.get("sop10", {})
    print(fn)
    print("  receipt_sha256:", d.get("receipt_sha256"))
    print("  sop9 non_default:", sop9.get("non_default_branch_count"), "open_prs:", sop9.get("open_pr_count"))
    print("  sop10 keys:", list(sop10.keys()) if isinstance(sop10, dict) else sop10)
    if isinstance(sop10, dict):
        for k, v in sop10.items():
            if isinstance(v, list):
                print(f"    sop10[{k}] len={len(v)}")
            elif isinstance(v, dict):
                print(f"    sop10[{k}] keys={list(v.keys())[:6]} len={len(v)}")
            else:
                print(f"    sop10[{k}]={v}")
