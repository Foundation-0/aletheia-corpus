#!/usr/bin/env python3
"""Phase-4 Independent Local Lean 4.36.0 `leanchecker --fresh` Re-Verification for EXP-SGQ4-V2.

Designed for strict low-RAM discipline on the local host:
- workers=1 (single sequential worker, < 150 MiB peak self RSS)
- Invoked via `host_resource_guard.py --pool lean --wait-seconds 120 --exec -- ...`
- Subprocess isolation with `start_new_session=True` + `os.killpg` on timeout (ORPHAN=0)
- Verifies 100% of unique accepted `test_pure_init` proofs from `artifacts/v2_verified_test_proofs.json`
"""

from __future__ import annotations

import argparse
import os
import resource
import sys
import time
from pathlib import Path
from typing import Any

_THIS_DIR = Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

from sgq4_common import (
    canonical_json_bytes,
    dumps_pretty_json_lf,
    load_strict_json_file,
    loads_strict_json,
    require_ok,
    sha256_bytes,
    write_atomic_text_lf,
)
from sgq4_dataset import materialize_record
from sgq4_lean_verifier import SharedOleanPrefixCache, verify_proof

STUDY_DIR = Path(__file__).resolve().parent
DATA_DIR = STUDY_DIR / "data"
ARTIFACTS_DIR = STUDY_DIR / "artifacts"


def _peak_self_rss_mib() -> float:
    ru = resource.getrusage(resource.RUSAGE_SELF)
    return round(float(ru.ru_maxrss) / 1024.0, 2)


def run_local_reverify_v2(
    *,
    proofs_json_path: Path,
    report_out_path: Path,
    lean_timeout_s: float = 20.0,
    leanchecker_timeout_s: float = 90.0,
) -> dict[str, Any]:
    t0 = time.monotonic()
    doc = load_strict_json_file(proofs_json_path)
    # Fail-closed integrity check on exported accepted proofs payload_sha256
    recorded_sha = str(doc.get("payload_sha256", ""))
    core_for_sha = {k: v for k, v in doc.items() if k != "payload_sha256"}
    computed_sha = sha256_bytes(canonical_json_bytes(core_for_sha))
    require_ok(
        bool(recorded_sha) and recorded_sha == computed_sha,
        "ERR_REVERIFY_PAYLOAD_SHA",
        f"Input verified proofs payload_sha256 mismatch: recorded={recorded_sha[:16]} computed={computed_sha[:16]}",
    )
    items = list(doc.get("items", []))
    adapter_sha = str(doc.get("adapter_weights_sha256", ""))
    require_ok(len(items) > 0, "ERR_REVERIFY_EMPTY", "No accepted proofs found to re-verify")

    mod_sources = load_strict_json_file(DATA_DIR / "module_sources.json")
    test_by_id: dict[str, dict[str, Any]] = {}
    for ln in (DATA_DIR / "test_pure_init.jsonl").read_text(encoding="utf-8").splitlines():
        if ln.strip():
            rec = materialize_record(loads_strict_json(ln), mod_sources)
            test_by_id[str(rec["record_id"])] = rec

    needed_ids = sorted({str(it["record_id"]) for it in items})
    needed_recs: list[dict[str, Any]] = []
    for rid in needed_ids:
        require_ok(rid in test_by_id, "ERR_REVERIFY_REC_MISSING", f"Record {rid} missing from test_pure_init.jsonl")
        needed_recs.append(test_by_id[rid])

    passed = 0
    failed = 0
    axiom_violations = 0
    failures: list[dict[str, Any]] = []

    with SharedOleanPrefixCache(axiom_mode="pure_init") as prefix_cache:
        pfx_stats = prefix_cache.build_from_records(
            needed_recs,
            workers=1,
            lean_timeout_s=max(20.0, float(lean_timeout_s)),
        )
        for idx, it in enumerate(items):
            rid = str(it["record_id"])
            proof_txt = str(it["proof"])
            rec = test_by_id[rid]
            ver = verify_proof(
                context_prefix=rec["context_prefix"],
                expected_statement_signature=rec["statement_signature"],
                theorem_name=rec["theorem_name"],
                qualified_name=rec.get("qualified_name"),
                candidate_text=proof_txt,
                axiom_mode="pure_init",
                submission_mode="auto",
                unwrap_markdown=True,
                use_leanchecker_fresh=True,
                allow_shaped_partial=False,
                lean_timeout_s=float(lean_timeout_s),
                leanchecker_timeout_s=float(leanchecker_timeout_s),
                lean_threads=1,
                prefix_cache=prefix_cache,
            )
            ok = bool(ver.get("verified") is True and ver.get("leanchecker_fresh_ok") is True and ver.get("axiom_ok") is True)
            if ok:
                passed += 1
            else:
                failed += 1
                if ver.get("axiom_ok") is False:
                    axiom_violations += 1
                failures.append(
                    {
                        "index": idx,
                        "record_id": rid,
                        "theorem_name": rec["theorem_name"],
                        "error_code": ver.get("error_code"),
                        "error_detail": str(ver.get("error_detail", ""))[:200],
                    }
                )

    core = {
        "schema": "sgq4_v2_local_reverify_report.v1",
        "study_id": "EXP-SGQ4-V2",
        "adapter_weights_sha256": adapter_sha,
        "workers": 1,
        "solved_union_theorems": len(needed_ids),
        "unique_accepted_proofs_tested": len(items),
        "passed_leanchecker_fresh": passed,
        "failed_count": failed,
        "axiom_violations": axiom_violations,
        "all_passed": (failed == 0 and axiom_violations == 0 and passed == len(items)),
        "failures": failures,
        "prefix_cache_stats": pfx_stats,
        "peak_self_rss_mib": _peak_self_rss_mib(),
        "wall_s": round(time.monotonic() - t0, 2),
    }
    report = dict(core)
    report["payload_sha256"] = sha256_bytes(canonical_json_bytes(core))
    write_atomic_text_lf(report_out_path, dumps_pretty_json_lf(report))
    return report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Local 1-worker leanchecker --fresh re-verification for EXP-SGQ4-V2")
    parser.add_argument("--proofs", type=str, default=str(ARTIFACTS_DIR / "v2_verified_test_proofs.json"))
    parser.add_argument("--out", type=str, default=str(ARTIFACTS_DIR / "v2_local_reverify_report.json"))
    args = parser.parse_args(argv)
    rep = run_local_reverify_v2(proofs_json_path=Path(args.proofs), report_out_path=Path(args.out))
    print(dumps_pretty_json_lf(rep))
    return 0 if rep["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
