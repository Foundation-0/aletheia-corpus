#!/usr/bin/env python3
"""Verify 100% of eval_48 + harvest_48 reference proofs with live Lean 4.36.0 + leanchecker --fresh."""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import json
import sys
import time
from pathlib import Path

SRC_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/baseten_recursive_loom/src")
sys.path.insert(0, str(SRC_DIR))

import benchmark_gen as bg
import pure_init_purifier as pip


def _check_one(task: dict, lean_bin: str, lc_bin: str) -> dict:
    res = pip.verify_lean_proof_hardened(
        prelude=task["prelude"],
        signature=task["signature"],
        theorem_name=task["theorem_name"],
        proof_body=task["reference_proof"],
        lean_bin=lean_bin,
        leanchecker_bin=lc_bin,
        timeout_sec=20.0,
        run_leanchecker=True,
    )
    return {"task_id": task["task_id"], "passed": res.passed, "status": res.status, "axioms": res.axioms, "diag": res.diagnostic}


def main() -> int:
    t0 = time.monotonic()
    lean_bin, lc_bin = pip.discover_lean_bins()
    splits = bg.generate_disjoint_loom_splits()
    all_tasks = splits["eval_tasks"] + splits["harvest_tasks"]
    with ThreadPoolExecutor(max_workers=8) as ex:
        results = list(ex.map(lambda t: _check_one(t, lean_bin, lc_bin), all_tasks))
    passed = sum(1 for r in results if r["passed"])
    failed = [r for r in results if not r["passed"]]
    bundle_fresh = pip.certify_bundle_leanchecker_fresh(
        [
            {
                "prelude": t["prelude"],
                "signature": t["signature"],
                "theorem_name": t["theorem_name"],
                "proof_body": t["reference_proof"],
            }
            for t in all_tasks
        ],
        lean_bin=lean_bin,
        leanchecker_bin=lc_bin,
        timeout_sec=180.0,
    )
    print(
        json.dumps(
            {
                "total": len(results),
                "passed": passed,
                "failed_count": len(failed),
                "bundle_leanchecker_fresh": bundle_fresh,
                "wall_s": round(time.monotonic() - t0, 2),
                "contamination_check": splits["contamination_check"],
                "eval_sha256": splits["eval_sha256"],
                "harvest_sha256": splits["harvest_sha256"],
                "failures": failed[:5],
            },
            indent=2,
        )
    )
    return 0 if (not failed and bundle_fresh.get("all_pure_init")) else 1


if __name__ == "__main__":
    raise SystemExit(main())
