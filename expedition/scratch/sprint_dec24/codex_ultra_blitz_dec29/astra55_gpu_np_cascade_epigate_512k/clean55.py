"""Verify every worker receipt before irreversibly removing its study readouts."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from checks55 import *

if __name__ == "__main__":
    seals()
    coverage = dict(Counter(r["status"] for r in inventory()))
    worker_table()
    heads = {k: h for k, h in obj("LOCK.json")["artifacts"].items() if k.endswith(".pt")}
    check(len(heads) == 6 and set(weights()) == set(heads), "head inventory")
    for k, h in heads.items():
        check(digest(k) == h, "head digest")
    for k in heads:
        Path(k).unlink()
    dump(
        "CLEANUP.json",
        dict(time_ns=time.time_ns(), removed=heads, weights=len(weights()), coverage=coverage),
    )
    cleaned()
    print("Verified and removed six head bundles. WEIGHTS=0")
