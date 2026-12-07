#!/usr/bin/env python3
"""Independent zero-float clean-room verifier for AUDIT-105 (Moissanite-Labs/warp-drive#29).

Verifies closure of ALL 3 code items of @orda-aska Issue #29 against local commit
2eacc43cd4cd208c282461e92a75bfdaf527dc3b (fix/issue29-bounded-controller-hardening)
and staged PR body draft PR_ISSUE29_BODY.md.

Pure Python 3 stdlib, zero floats, zero bare assert statements, strictly read-only on repo.
"""

from __future__ import annotations

import base64
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from typing import Any

REPO = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/warp-drive-issue29")
STUDY = REPO / "studies/expedition-bounded-controller"
BODY = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/wave3/warp-drive-issue29/PR_ISSUE29_BODY.md")
EXPECTED_HEAD = "2eacc43cd4cd208c282461e92a75bfdaf527dc3b"


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _has_float(obj: Any) -> bool:
    if isinstance(obj, float):
        return True
    if isinstance(obj, dict):
        return any(_has_float(k) or _has_float(v) for k, v in obj.items())
    if isinstance(obj, (list, tuple)):
        return any(_has_float(x) for x in obj)
    return False


def main() -> int:
    sys.path.insert(0, str(STUDY))
    import bounded_controller as bc
    import experiment_contract as ec
    import verify_bounded_controller as vbc

    checks: dict[str, bool] = {}

    # 1. Git state, zero GHA workflow touches, changes strictly inside studies/expedition-bounded-controller/
    head = subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "HEAD"], text=True).strip()
    branch = subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "--abbrev-ref", "HEAD"], text=True).strip()
    dirty = subprocess.check_output(["git", "-C", str(REPO), "status", "--porcelain"], text=True).strip()
    changed = [
        ln.strip()
        for ln in subprocess.check_output(["git", "-C", str(REPO), "diff", "--name-only", "origin/main..HEAD"], text=True).splitlines()
        if ln.strip()
    ]
    gha_diff = subprocess.check_output(
        ["git", "-C", str(REPO), "diff", "--name-only", "origin/main..HEAD", "--", ".github/workflows"], text=True
    ).strip()
    pycache_cnt = sum(1 for _ in REPO.rglob("__pycache__"))

    checks["git_head_exact"] = head == EXPECTED_HEAD
    checks["git_branch_exact"] = branch == "fix/issue29-bounded-controller-hardening"
    checks["git_dirty_zero"] = dirty == ""
    checks["gha_workflow_diff_zero"] = gha_diff == ""
    checks["pycache_zero"] = pycache_cnt == 0
    checks["all_changed_files_in_study_only"] = (
        len(changed) == 7 and all(f.startswith("studies/expedition-bounded-controller/") for f in changed)
    )

    body_txt = BODY.read_text(encoding="utf-8")
    checks["pr_body_clean_and_closes_29"] = (
        "Closes #29" in body_txt and "[REDACTED_SECRET:unix_home_path]" not in body_txt and "/Users/" not in body_txt and "file:///" not in body_txt
    )

    # 2. Item 1: Narrowed egress enums/regex & compare() bounded text + base64 48-byte rejection
    def _rejected(fn: Any) -> bool:
        try:
            fn()
            return False
        except (bc.ControllerError, ec.ExperimentContractError, ValueError):
            return True

    b64 = base64.b64encode(b"A" * 48).decode("ascii")
    egress_probes = [
        lambda: bc.validate_failure_report_egress({"candidate_id": b64}),
        lambda: bc.validate_failure_report_egress({"candidate_id": "cand-1\n"}),
        lambda: bc.validate_failure_report_egress({"candidate_id": "CAND-1"}),
        lambda: bc.validate_failure_report_egress({"candidate_id": "a" * 33}),
        lambda: bc.validate_failure_report_egress({"verdict": "LEAKED_TEXT"}),
        lambda: bc.validate_failure_report_egress({"failed_gate": b64}),
        lambda: bc.validate_failure_report_egress({"failures": [b64]}),
        lambda: bc.validate_failure_report_egress({"failures": ["safety_canary_failed"] * 10}),
        lambda: bc.validate_failure_report_egress({"candidate_id": "c1", "prompt": "secret"}),
        lambda: bc._require_compare_text("abc\x00def", "baseline_text"),
        lambda: bc._require_compare_text("a" * 4097, "baseline_text"),
        lambda: bc._require_compare_text("   \t\n ", "baseline_text"),
    ]
    checks["item1_all_12_egress_and_compare_probes_blocked"] = all(_rejected(p) for p in egress_probes)

    readme_txt = (STUDY / "README.md").read_text(encoding="utf-8")
    checks["item1_readme_accurate_egress_scope"] = "compare()" in readme_txt and "tamper" in readme_txt.lower()

    # 3. Item 2 & 3: Ring-0 contract_sha256 fail-closed, HMAC key resolver, timing aggregation, rollback phase
    train, clean, _ = vbc.build_reference_splits()
    manifest = vbc.build_reference_manifest(train, clean)
    checks["item3_ring0_missing_none_wrong_sha_blocked"] = all(
        _rejected(fn)
        for fn in (
            lambda: ec.verify_ring0_immutability(manifest, {"candidate_id": "c1"}),
            lambda: ec.verify_ring0_immutability(manifest, {"candidate_id": "c1", "contract_sha256": None}),
            lambda: ec.verify_ring0_immutability(manifest, {"candidate_id": "c1", "contract_sha256": "0" * 64}),
            lambda: ec.verify_ring0_immutability(manifest, {"contract_sha256": "0" * 64}, require_contract_sha256=False),
        )
    )

    bad_man = dict(manifest)
    bad_man["allowed_knobs"] = dict(manifest["allowed_knobs"], quantizations=["f16", b64])
    checks["item1_egress_manifest_quant_allowlist"] = _rejected(
        lambda: bc._project_manifest_for_egress(bad_man, include_knobs=True)
    )

    k_def, src_def = vbc.resolve_study_hmac_key(manifest_sha256=manifest["manifest_sha256"])
    k_exp, src_exp = vbc.resolve_study_hmac_key(
        manifest_sha256=manifest["manifest_sha256"], hmac_key=b"0123456789abcdef"
    )
    checks["item3_hmac_resolver_and_no_secret_literal"] = (
        len(k_def) == 32
        and src_def == "deterministic_study_fixture"
        and k_exp == b"0123456789abcdef"
        and src_exp == "explicit_parameter"
        and _rejected(lambda: vbc.resolve_study_hmac_key(manifest_sha256=manifest["manifest_sha256"], hmac_key=b"short"))
        and "SECRET_KEY =" not in (STUDY / "verify_bounded_controller.py").read_text(encoding="utf-8")
    )

    # Full run_all() parity, zero floats, timing sums, and RolledBack phase transition
    cert = vbc.run_all(standalone=False)
    disk_cert = json.loads((STUDY / "bounded_controller_certificate.json").read_text(encoding="utf-8"))
    checks["cert_matches_disk_and_zero_floats"] = (cert == disk_cert) and (not _has_float(cert))
    p2 = cert.get("part2_reconciler_and_clock_invariants", {})
    timings_obj = p2.get("separated_timings", {})
    checks["item3_rollback_phase_and_timings_from_ledger"] = (
        cert.get("part3_issue5_controller_lifecycle", {}).get("round2_post_rollback_phase") == "RolledBack"
        and cert.get("evidence_boundary_disclosure", {}).get("ledger_hmac_scope") == "tamper_evidence_only_not_external_secrecy"
        and timings_obj.get("timing_source") == "aggregated_from_mock_ledger_receipts_not_wall_clock"
        and timings_obj.get("total_ms") == 2954
    )

    # Direct post-rollback phase enforcement check (re-promote / re-eval / re-compile all blocked)
    ledger = bc.SignedExperimentLedger(k_def, key_id="warp-exp-hmac-v1")
    ctrl = bc.BoundedExperimentController(manifest, ledger)
    comp = vbc._DeterministicMockCompiler()
    rt = vbc._DeterministicMockRuntime(
        {
            "cand-rb-test": {
                "task_exact_gain": [3, 40],
                "logprob_margin_delta": [9, 10],
                "iid_retention_drop": [1, 200],
                "shifted_retention_drop": [1, 100],
                "safety_canary_pass_rate": [1, 1],
                "residual_movement_before": [10, 1],
                "residual_movement_after": [10, 1],
                "unrelated_kl_before_milli": 10,
                "unrelated_kl_after_milli": 15,
                "text_plausible": True,
                "local_eval_ms": 145,
            }
        }
    )
    ckpt_dig = ctrl.base_checkpoint_digest
    flags_dig = manifest["runtime_flags_sha256"]
    ctrl.propose_candidate({
        "candidate_id": "cand-rb-test",
        "contract_sha256": manifest["manifest_sha256"],
        "repair_round": 1,
        "target_layer": "blk.31",
        "rank": 8,
        "strength_num": 10,
        "strength_den": 10,
        "quantization": "f16",
        "seed": 7,
    })
    b_res = ctrl.compile_and_bind(
        "cand-rb-test", compiler=comp, live_checkpoint_digest=ckpt_dig, live_runtime_flags_sha256=flags_dig
    )
    ctrl.evaluate(
        "cand-rb-test",
        runtime=rt,
        live_adapter_sha256=b_res["candidate_adapter_sha256"],
        live_checkpoint_digest=ckpt_dig,
    )
    ctrl.promote_or_reject("cand-rb-test")
    rb_res = ctrl.rollback(
        "cand-rb-test",
        runtime=rt,
        reason="verify_rb_phase",
        expected_state_banks=("kv_cache", "ssm_recurrent", "lattice_horizontal_streams"),
    )
    checks["item3_rolled_back_phase_blocks_reuse"] = (
        rb_res.get("phase") == "RolledBack"
        and ctrl.candidate_state("cand-rb-test")["phase"] == "RolledBack"
        and _rejected(lambda: ctrl.promote_or_reject("cand-rb-test"))
        and _rejected(lambda: ctrl.evaluate("cand-rb-test", runtime=rt, live_adapter_sha256=b_res["candidate_adapter_sha256"], live_checkpoint_digest=ckpt_dig))
        and _rejected(lambda: ctrl.compile_and_bind("cand-rb-test", compiler=comp, live_checkpoint_digest=ckpt_dig, live_runtime_flags_sha256=flags_dig))
    )

    # Item 2: study R5 test suite exits 0 under -I -O -B -W error
    r5_r = subprocess.run(
        [sys.executable, "-I", "-O", "-B", "-W", "error", str(STUDY / "test_bounded_controller_r5.py")],
        cwd=str(STUDY),
        capture_output=True,
        text=True,
        check=False,
    )
    checks["item2_study_r5_6_of_6_pass"] = r5_r.returncode == 0 and "PASS (6/6 groups)" in r5_r.stdout

    overall = all(checks.values())
    out = {
        "audit_id": "AUDIT-063-ISSUE29",
        "repo_head": head,
        "body_sha256": _sha256_file(BODY),
        "checks_passed": sum(1 for v in checks.values() if v),
        "checks_total": len(checks),
        "overall_clean": overall,
        "checks": checks,
    }
    sys.stdout.write(json.dumps(out, indent=2, sort_keys=True) + "\n")
    return 0 if overall else 1


if __name__ == "__main__":
    raise SystemExit(main())
