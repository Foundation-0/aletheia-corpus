#!/usr/bin/env python3
"""Independent zero-float clean-room verifier for AUDIT-089R2 (Proven-Commons/mcproof#16).

Verifies closure of ALL 7 items in @orda-aska Review 6011158111 PLUS both red-team
amendments (PR16-RT-01 Unicode Variation Selectors / Mn, PR16-RT-02 checkpoint budget/flip
invalidation) against local HEAD d8e92d84201ae5d840816cbd2733bdb4755b18fa.

Pure Python 3 stdlib, zero floats, zero bare assert statements, strictly read-only on repo.
"""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import Any

REPO = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/mcproof-hardening")
DRAFT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/wave3/mcproof/pr16_review_reply_and_body.md")
EXPECTED_HEAD = "d8e92d84201ae5d840816cbd2733bdb4755b18fa"
EXPECTED_DRAFT_SHA = "7c32b8093dc508ccdd9589b6445ff77cad91f811ab1121e2e817bbedaf2d0720"
HEX64 = "a" * 64


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _base_cert(**extra: Any) -> dict[str, Any]:
    cert: dict[str, Any] = {
        "epistemic_status": "VERIFIED",
        "witness_or_proof_sha256": HEX64,
        "tcb_pins": {"tcb_manifest_verified": True, "checker_sha256": HEX64},
    }
    cert.update(extra)
    return cert


def _rules(rep: dict[str, Any]) -> list[str]:
    return [str(f["rule"]) for f in rep.get("findings", [])]


def main() -> int:
    sys.path.insert(0, str(REPO / "src"))
    from mcproof.domain_protocol import (
        audit_portfolio_bounds,
        audit_transition_certificate,
        run_restricted_sandbox_cell,
        verify_rational_lp_certificate,
    )
    from mcproof.repair_loop import (
        evaluate_early_stop_eligibility,
        run_repair_item,
        run_repair_split,
        summarize_oracle_grader_gap,
    )

    checks: dict[str, bool] = {}

    # 1. Git state & draft integrity (read-only)
    head = subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "HEAD"], text=True).strip()
    branch = subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "--abbrev-ref", "HEAD"], text=True).strip()
    dirty = subprocess.check_output(["git", "-C", str(REPO), "status", "--porcelain"], text=True).strip()
    ab = subprocess.check_output(
        ["git", "-C", str(REPO), "rev-list", "--left-right", "--count", "origin/feat/hardening-mcp-gaps-and-issue12...HEAD"],
        text=True,
    ).strip()
    pycache_cnt = sum(1 for _ in REPO.rglob("__pycache__")) + sum(1 for _ in REPO.rglob(".pytest_cache"))
    draft_sha = _sha256_file(DRAFT)
    draft_txt = DRAFT.read_text(encoding="utf-8")

    checks["git_head_exact"] = head == EXPECTED_HEAD
    checks["git_branch_exact"] = branch == "feat/hardening-mcp-gaps-and-issue12"
    checks["git_ahead_1_or_pushed"] = ab in ("0\t1", "0\t0")
    checks["git_dirty_zero"] = dirty == ""
    checks["pycache_zero"] = pycache_cnt == 0
    checks["draft_sha_exact"] = draft_sha == EXPECTED_DRAFT_SHA
    checks["draft_no_external_vault_claims"] = all(
        tok not in draft_txt for tok in ("126/126", "33/33", "check_081", "AUDIT-089R", "39/39", "/home/", "file:///")
    )
    checks["draft_mentions_fullmatch_and_head"] = ("re.fullmatch" in draft_txt) and (EXPECTED_HEAD in draft_txt)

    # 2. Item 5: 47/47 named rules in domain_protocol.py covered in tests/
    dp_src = (REPO / "src/mcproof/domain_protocol.py").read_text(encoding="utf-8")
    dp_rules = sorted(set(re.findall(r'"rule"\s*:\s*"([A-Z0-9_]+)"', dp_src)))
    tests_src = "\n".join(p.read_text(encoding="utf-8") for p in sorted((REPO / "tests").glob("test_*.py")))
    missing_rules = [r for r in dp_rules if r not in tests_src]
    checks["all_47_named_rules_covered"] = (len(dp_rules) == 47) and (len(missing_rules) == 0)

    # 3. Item 1: backward-compat default + strict best-turn retention (@orda-aska verbatim witness)
    it = {"id": "WIT-B-1", "family": "B", "prompt": "p"}
    gen = lambda _p, t: f"c{t}"
    inf_lint = lambda _p, _c: {"passed": True, "epistemic_status": "LINT_PASS", "findings": []}
    ev_t1 = lambda _i, c: {"passed": c == "c1", "findings": []}
    r_def = run_repair_item(it, gen, max_turns=4, inference_oracle_fn=inf_lint, eval_grader_fn=ev_t1, include_plane1_retrieval=False)
    r_str = run_repair_item(
        it, gen, max_turns=4, inference_oracle_fn=inf_lint, eval_grader_fn=ev_t1, include_plane1_retrieval=False, forbid_subtier_early_stop=True
    )
    checks["i1_default_stops_turn1_passed"] = (r_def["turns_used"] == 1) and (r_def["passed"] is True) and (r_def["inference_certified"] is True)
    checks["i1_strict_retains_turn1_passed"] = (
        (r_str["turns_used"] == 4)
        and (r_str["passed"] is True)
        and (r_str["best_oracle_pass_turn"] == 1)
        and all(r_str[f"pass_at_{k}"] is True for k in range(1, 5))
    )

    # 4. Item 2 + PR16-RT-01: dual witness keys, blank Unicode, Variation Selectors / Mn, nested empty, NFD positive control
    for st in ("VERIFIED", "PROVEN"):
        rep = audit_transition_certificate(_base_cert(epistemic_status=st, witness="U", winning_witness="", proven_floor=1))
        checks[f"i2_dual_empty_{st.lower()}"] = (rep["passed"] is False) and ("CERT_UNWITNESSED_VERIFIED_OPTIMUM" in _rules(rep))

    bad_blanks = ("\u2800", "\u3164", "\uffa0", "\u00ad", "\ufe00", "\ufe0f", "\U000e0100", "\u180b", "\u0301")
    checks["i2_rt01_blank_and_vs_witness_rejected"] = all(
        audit_transition_certificate(_base_cert(witness=b, proven_floor=1))["passed"] is False for b in bad_blanks
    )
    checks["i2_rt01_blank_and_vs_engine_rejected"] = all(
        audit_transition_certificate(_base_cert(differential_match=True, oracles_checked=["engine_a", b]))["passed"] is False
        for b in bad_blanks
    )
    checks["i2_rt01_blank_and_vs_control_rejected"] = all(
        audit_transition_certificate(
            _base_cert(must_fail_controls=[b], control_records=[{"name": b, "oracle_invoked": True, "unexpectedly_passed": False}])
        )["passed"]
        is False
        for b in bad_blanks
    )
    checks["i2_rt01_nfd_accented_positive_control"] = (
        audit_transition_certificate(_base_cert(witness="e\u0301", proven_floor=2))["passed"] is True
        and audit_transition_certificate(_base_cert(differential_match=True, oracles_checked=["e\u0301", "b"]))["passed"] is True
    )
    checks["i2_nested_empty_containers_rejected"] = all(
        audit_transition_certificate(_base_cert(witness=w, proven_floor=1))["passed"] is False
        for w in ([], [[]], [{}], [[], {}], [{"a": ""}], [{"\ufe00": 1}], [{"a": "\u2800"}])
    )

    # 5. Item 3: omitted control_records fails closed in Python API AND live `mcproof audit-cert` CLI subprocess
    omitted_payload = _base_cert(must_fail_controls=["c1"])
    r_omitted = audit_transition_certificate(omitted_payload)
    checks["i3_omitted_control_records_api"] = (r_omitted["passed"] is False) and (
        _rules(r_omitted) == ["CERT_A6_CONTROL_COVERAGE_INCOMPLETE"]
    )
    cli_env = {"PYTHONPATH": str(REPO / "src"), "PATH": os.environ.get("PATH", "/usr/bin:/bin"), "PYTHONDONTWRITEBYTECODE": "1"}
    cli_proc = subprocess.run(
        [sys.executable, "-B", "-m", "mcproof.cli", "--json", "audit-cert", "-"],
        input=json.dumps(omitted_payload),
        text=True,
        capture_output=True,
        env=cli_env,
        check=False,
    )
    cli_doc = json.loads(cli_proc.stdout)
    checks["i3_omitted_control_records_cli"] = (
        (cli_proc.returncode == 1)
        and (cli_doc.get("epistemic_status") == "REJECTED")
        and ("CERT_A6_CONTROL_COVERAGE_INCOMPLETE" in [f["rule"] for f in cli_doc.get("findings", [])])
    )

    # 6. Item 4 + PR16-RT-02: gap counting on disabled family, eligibility wiring, checkpoint invalidation (disable, shrink, max1 flip)
    ev_fail = lambda _i, _c: {"passed": False, "findings": []}
    with tempfile.TemporaryDirectory(prefix="chk088_ckpt_") as td:
        ck = Path(td) / "ckpt.jsonl"
        s1 = run_repair_split([it], gen, max_turns=4, inference_oracle_fn=inf_lint, eval_grader_fn=ev_fail, include_plane1_retrieval=False, checkpoint_jsonl=ck)
        s2 = run_repair_split(
            [it], gen, max_turns=4, inference_oracle_fn=inf_lint, eval_grader_fn=ev_fail, include_plane1_retrieval=False, checkpoint_jsonl=ck, early_stop_disabled_families=frozenset({"B"})
        )
        checks["i4_ckpt_invalidated_on_disable"] = (s1["items"][0]["turns_used"] == 1) and (s2["items"][0]["turns_used"] == 4)
        checks["i4_gap_measured_on_disabled_family"] = (
            s2["oracle_grader_gap"]["by_family"]["B"]["oracle_passes"] == 1
            and s2["oracle_grader_gap"]["by_family"]["B"]["false_pass_rate_frac"] == "1/1"
            and s2["early_stop_eligibility"]["B"]["reason"] == "ORACLE_GAP_EXCEEDS_THRESHOLD"
        )
        # PR16-RT-02a: max_turns shrink 4 -> 2 invalidates 4-turn cached item
        s3 = run_repair_split(
            [it], gen, max_turns=2, inference_oracle_fn=inf_lint, eval_grader_fn=ev_fail, include_plane1_retrieval=False, checkpoint_jsonl=ck, early_stop_disabled_families=frozenset({"B"})
        )
        checks["rt02_ckpt_invalidated_on_max_turns_shrink"] = (s3["max_turns"] == 2) and (s3["items"][0]["turns_used"] == 2) and (s3["items"][0]["max_turns"] == 2)

        # PR16-RT-02b: max_turns=1 allow_early_stop True -> False invalidates certified record
        ck2 = Path(td) / "ckpt_m1.jsonl"
        _ = run_repair_split([it], gen, max_turns=1, inference_oracle_fn=inf_lint, eval_grader_fn=ev_fail, include_plane1_retrieval=False, checkpoint_jsonl=ck2)
        s4 = run_repair_split(
            [it], gen, max_turns=1, inference_oracle_fn=inf_lint, eval_grader_fn=ev_fail, include_plane1_retrieval=False, checkpoint_jsonl=ck2, early_stop_disabled_families=frozenset({"B"})
        )
        checks["rt02_ckpt_invalidated_on_max1_disable"] = (
            s4["items"][0]["inference_certified"] is False and s4["items"][0]["allow_early_stop"] is False
        )

        # PR16-RT-02c: max_turns=1 forbid_subtier_early_stop False -> True invalidates subtier-certified record
        ck3 = Path(td) / "ckpt_m1_sub.jsonl"
        _ = run_repair_split([it], gen, max_turns=1, inference_oracle_fn=inf_lint, eval_grader_fn=ev_fail, include_plane1_retrieval=False, checkpoint_jsonl=ck3, forbid_subtier_early_stop=False)
        s5 = run_repair_split([it], gen, max_turns=1, inference_oracle_fn=inf_lint, eval_grader_fn=ev_fail, include_plane1_retrieval=False, checkpoint_jsonl=ck3, forbid_subtier_early_stop=True)
        checks["rt02_ckpt_invalidated_on_max1_forbid_subtier"] = (
            s5["items"][0]["inference_certified"] is False and s5["items"][0]["forbid_subtier_early_stop"] is True
        )

    # 7. Item 7 + Sandbox + LP sanity
    r_w7 = audit_portfolio_bounds([{"id": "U1", "proven_floor": 1, "shortest_known": 1, "epistemic_status": " VERIFIED"}])
    r_w7_non_str = audit_portfolio_bounds([{"id": "U1", "proven_floor": 1, "shortest_known": 1, "epistemic_status": 123}])
    checks["i7_portfolio_padded_verified_rejected"] = (r_w7["passed"] is False) and (_rules(r_w7) == ["CERT_F07_UNVERIFIED_CALLER_BOUNDS"])
    checks["i7_portfolio_non_str_status_rejected"] = (r_w7_non_str["passed"] is False) and (_rules(r_w7_non_str) == ["CERT_FIELD_TYPE_INVALID"])
    sbx_bad = run_restricted_sandbox_cell("print(1)", injected_globals={"x\n": 1})
    checks["sandbox_trailing_newline_key_rejected"] = (sbx_bad["ok"] is False) and (sbx_bad["ast_rejected"] is True)
    lp_empty = verify_rational_lp_certificate({"mode": "bounds", "A": [], "b": [], "c": [], "y": [], "claimed_lower_bound": 0})
    checks["lp_empty_system_rejected"] = (lp_empty["passed"] is False) and (_rules(lp_empty) == ["LP_CERT_EMPTY_SYSTEM"])

    overall = all(checks.values())
    out = {
        "audit_id": "AUDIT-089R2",
        "repo_head": head,
        "draft_sha256": draft_sha,
        "named_rules_total": len(dp_rules),
        "named_rules_missing": len(missing_rules),
        "checks_passed": sum(1 for v in checks.values() if v),
        "checks_total": len(checks),
        "overall_clean": overall,
        "checks": checks,
    }
    sys.stdout.write(json.dumps(out, indent=2, sort_keys=True) + "\n")
    return 0 if overall else 1


if __name__ == "__main__":
    raise SystemExit(main())
