#!/usr/bin/env python3
"""
R5 Mutation-Hardened Independent Test Suite for AUDIT-089 (mcproof_audit.py).

Runs cleanly under: python3 -I -O -B -W error test_r5_mcproof_audit.py
Zero floats. Zero bare asserts. Pure Python 3 stdlib only.
"""

from __future__ import annotations

import hashlib
import io
import json
import subprocess
import sys
import tempfile
from contextlib import redirect_stdout
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable

for _p in (str(Path.cwd()), str(Path(__file__).resolve().parent)):
    if _p not in sys.path:
        sys.path.append(_p)

import mcproof_audit as ma


H1 = "a" * 64
H2 = "b" * 64
Z64 = "0" * 64


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"TEST_FAIL: {msg}")


def expect_error(fn: Callable[[], Any], code: str, label: str) -> None:
    try:
        fn()
    except ma.AuditError as exc:
        check(exc.code == code, f"{label}: expected {code}, got {exc.code} ({exc})")
        return
    raise RuntimeError(f"TEST_FAIL: {label} did not raise AuditError({code})")


def base_verified(**extra: Any) -> dict[str, Any]:
    cert: dict[str, Any] = {
        "epistemic_status": "VERIFIED",
        "witness_or_proof_sha256": H1,
        "tcb_pins": {"tcb_manifest_verified": True, "checker_sha256": H1},
    }
    cert.update(extra)
    return cert


def test_primitives_and_manifest_verifiers() -> None:
    check(ma.as_exact_bool(True, "b") is True, "exact bool True")
    check(ma.as_exact_bool(False, "b") is False, "exact bool False")
    expect_error(lambda: ma.as_exact_bool(1, "b"), "ERR_INVALID_BOOL", "reject int bool")

    check(ma.as_exact_nonneg_int(0, "c") == 0, "zero count valid")
    check(ma.as_exact_nonneg_int(5, "c") == 5, "pos count valid")
    expect_error(lambda: ma.as_exact_nonneg_int(-1, "c"), "ERR_INVALID_COUNT", "reject negative count")
    expect_error(lambda: ma.as_exact_nonneg_int(True, "c"), "ERR_INVALID_COUNT", "reject bool count")
    expect_error(lambda: ma.as_exact_nonneg_int(float(3) / 2, "c"), "ERR_INVALID_COUNT", "reject float count")

    check(ma.parse_exact_rational(3, "r") == Fraction(3), "int rational")
    check(ma.parse_exact_rational("-5/7", "r") == Fraction(-5, 7), "frac string rational")
    check(ma.parse_exact_rational("42", "r") == Fraction(42), "int string rational")
    expect_error(lambda: ma.parse_exact_rational("3/4\n", "r"), "ERR_INVALID_RATIONAL", "Issue #8 trailing newline")
    expect_error(lambda: ma.parse_exact_rational(True, "r"), "ERR_INVALID_RATIONAL", "reject bool rational")
    expect_error(lambda: ma.parse_exact_rational(float(3) / 4, "r"), "ERR_INVALID_RATIONAL", "reject float rational")

    check(ma.is_visible_text("ok") is True, "visible text")
    check(ma.is_visible_text(" \u200b ") is False, "invisible text rejected")
    check(ma.is_visible_text(123) is False, "non-str text rejected")

    # Manifest verifier strictness (64-hex & 40-hex)
    ok64 = ma.verify_digest_manifest(dict(ma.PINNED_PATCH_DIGESTS), ma.PINNED_PATCH_DIGESTS, 64)
    check(ok64["all_verified"] is True and ok64["verified_count"] == 2, "64-hex manifest ok")
    ok40 = ma.verify_digest_manifest(dict(ma.PINNED_GIT_COMMITS), ma.PINNED_GIT_COMMITS, 40)
    check(ok40["all_verified"] is True and ok40["verified_count"] == 8, "40-hex manifest ok")
    expect_error(lambda: ma.verify_digest_manifest("bad", ma.PINNED_PATCH_DIGESTS, 64), "ERR_INVALID_MANIFEST", "non-mapping")
    expect_error(lambda: ma.verify_digest_manifest({}, ma.PINNED_PATCH_DIGESTS, 32), "ERR_INVALID_HEX_LEN", "bad hex len")
    bad_float = dict(ma.PINNED_PATCH_DIGESTS)
    bad_float["01_pr7_macos_portability.patch"] = float(314) / 100  # type: ignore[assignment]
    expect_error(lambda: ma.verify_digest_manifest(bad_float, ma.PINNED_PATCH_DIGESTS, 64), "ERR_INVALID_DIGEST_TYPE", "float digest rejected")
    bad_upper = dict(ma.PINNED_PATCH_DIGESTS)
    bad_upper["01_pr7_macos_portability.patch"] = "A" * 64
    expect_error(lambda: ma.verify_digest_manifest(bad_upper, ma.PINNED_PATCH_DIGESTS, 64), "ERR_INVALID_DIGEST_FORMAT", "uppercase hex rejected")
    bad_extra = dict(ma.PINNED_PATCH_DIGESTS)
    bad_extra["extra.patch"] = H1
    expect_error(lambda: ma.verify_digest_manifest(bad_extra, ma.PINNED_PATCH_DIGESTS, 64), "ERR_EXTRA_MANIFEST_KEY", "extra key rejected")
    bad_miss = dict(ma.PINNED_PATCH_DIGESTS)
    bad_miss.pop("01_pr7_macos_portability.patch")
    expect_error(lambda: ma.verify_digest_manifest(bad_miss, ma.PINNED_PATCH_DIGESTS, 64), "ERR_MISSING_MANIFEST_KEY", "missing key rejected")
    bad_val = dict(ma.PINNED_PATCH_DIGESTS)
    bad_val["01_pr7_macos_portability.patch"] = H1
    expect_error(lambda: ma.verify_digest_manifest(bad_val, ma.PINNED_PATCH_DIGESTS, 64), "ERR_DIGEST_MISMATCH", "mismatch rejected")

    # Directory & git helpers fail-closed paths
    expect_error(lambda: ma.compute_dir_digests(Path("no_such_dir_xyz"), ma.PINNED_PATCH_DIGESTS), "ERR_STAGED_DIR_MISSING", "missing dir")
    expect_error(lambda: ma.compute_git_oids(Path("no_such_repo_xyz")), "ERR_GIT_REPO_MISSING", "missing git repo")
    with tempfile.TemporaryDirectory() as td:
        tdir = Path(td)
        expect_error(lambda: ma.compute_dir_digests(tdir, ma.PINNED_PATCH_DIGESTS), "ERR_STAGED_FILE_MISSING", "missing file in dir")
        exp = {}
        for k in ma.PINNED_PATCH_DIGESTS:
            data = f"data:{k}\n".encode("utf-8")
            (tdir / k).write_bytes(data)
            exp[k] = hashlib.sha256(data).hexdigest()
        check(ma.compute_dir_digests(tdir, ma.PINNED_PATCH_DIGESTS) == exp, "compute_dir_digests exact")
        # Git repo missing refs & load_git_blob_json positive/negative
        grepo = tdir / "empty_repo"
        grepo.mkdir()
        subprocess.run(["git", "-C", str(grepo), "init", "-q"], check=True)
        expect_error(lambda: ma.compute_git_oids(grepo), "ERR_GIT_REF_MISSING", "missing git ref rejected")
        expect_error(lambda: ma.load_git_blob_json(Path("no_such_repo_xyz"), "HEAD:a.json"), "ERR_GIT_REPO_MISSING", "missing repo blob")
        expect_error(lambda: ma.load_git_blob_json(grepo, "HEAD:missing.json"), "ERR_LIVE_RECEIPT_READ", "missing blob rejected")
        (grepo / "sample.json").write_text('{"ok": true}\n', encoding="utf-8")
        subprocess.run(["git", "-C", str(grepo), "add", "sample.json"], check=True)
        subprocess.run(
            ["git", "-C", str(grepo), "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q", "-m", "init"],
            check=True,
        )
        check(ma.load_git_blob_json(grepo, "HEAD:sample.json") == {"ok": True}, "load_git_blob_json positive")


def test_pillar2_transition_cert_all_rules_and_mcp_gaps() -> None:
    # Clean positive controls (Two-Direction R3)
    check(ma.certify_transition_certificate_hardened(base_verified())["epistemic_status"] == "VERIFIED", "minimal VERIFIED")
    check(ma.certify_transition_certificate_hardened({"epistemic_status": "CONJECTURE"})["epistemic_status"] == "CONJECTURE", "CONJECTURE keeps status")
    check(
        ma.certify_transition_certificate_hardened(
            {"epistemic_status": "KNOWN", "citation": {"source": "S", "reference": "R", "artifact_sha256": H1}}
        )["epistemic_status"]
        == "KNOWN",
        "KNOWN valid citation",
    )
    check(
        ma.certify_transition_certificate_hardened(
            base_verified(
                epistemic_status="PROVEN",
                proven_floor=3,
                max_bound=3,
                witness=["a", "b", "c"],
                exact_optimum_reached=True,
                impl_invariant_checked=True,
                impl_goal_parity_checked=True,
                obs_projection_injective=True,
                complete_space=True,
                proof_mode="inductive_potential",
                step_consistency_violations=0,
            ),
            registered_artifact_digests=frozenset({H1}),
        )["epistemic_status"]
        == "VERIFIED",
        "full PROVEN valid",
    )

    # Bad registry & non-object
    expect_error(
        lambda: ma.certify_transition_certificate_hardened(base_verified(), registered_artifact_digests=frozenset({Z64})),
        "ERR_INVALID_REGISTRY",
        "all-zero digest in registry rejected",
    )
    expect_error(lambda: ma.certify_transition_certificate_hardened([1, 2]), "CERT_NOT_AN_OBJECT", "list cert rejected")

    # Issue #13 type confusion controls + recursive float & unconditional tcb_pins checks
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(extra_nested={"x": [float(3) / 2]})), "ERR_FLOAT_FORBIDDEN", "nested float in cert rejected")
    expect_error(lambda: ma.certify_transition_certificate_hardened({"epistemic_status": "CONJECTURE", "tcb_pins": "bad"}), "CERT_FIELD_TYPE_INVALID", "unconditional non-mapping tcb_pins rejected")
    expect_error(lambda: ma.certify_transition_certificate_hardened({"epistemic_status": "CONJECTURE", "tcb_pins": {"tcb_manifest_verified": "false"}}), "CERT_FIELD_TYPE_INVALID", "unconditional string false tcb_manifest_verified rejected")
    expect_error(lambda: ma.certify_transition_certificate_hardened({"epistemic_status": "CONJECTURE", "tcb_pins": {"checker_sha256": 123}}), "CERT_FIELD_TYPE_INVALID", "unconditional int checker_sha256 rejected")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(includes_hidden_state=0)), "CERT_FIELD_TYPE_INVALID", "int 0 flag")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(step_consistency_violations=-3)), "CERT_FIELD_TYPE_INVALID", "neg count")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(certified_lower_bound="bad")), "CERT_FIELD_TYPE_INVALID", "non-int lower bound")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(certified_lower_bound=float(3) / 2)), "ERR_FLOAT_FORBIDDEN", "GAP-03f float lower bound")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(proof_mode=123)), "CERT_FIELD_TYPE_INVALID", "non-str text field")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(witness=123)), "CERT_FIELD_TYPE_INVALID", "non-str/list witness")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(epistemic_status="PROVEN", proven_floor=1, witness=["   "])), "CERT_FIELD_TYPE_INVALID", "MCP-AUD-03b blank string in list witness")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(epistemic_status="PROVEN", proven_floor=1, witness=[None])), "CERT_FIELD_TYPE_INVALID", "MCP-AUD-03b None in list witness")

    # Issue #9 status checks
    expect_error(lambda: ma.certify_transition_certificate_hardened({}), "CERT_STATUS_ABSENT", "empty cert")
    expect_error(lambda: ma.certify_transition_certificate_hardened({"epistemic_status": "INVENTED"}), "CERT_STATUS_UNKNOWN", "unknown status")

    # A7 illegal tier swap & KNOWN citations
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(prior_status="LINT_PASS")), "CERT_A7_ILLEGAL_TIER_SWAP", "A7 LINT_PASS swap")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(valid_winning_witness=False)), "CERT_A7_ILLEGAL_TIER_SWAP", "A7 rejected witness")
    expect_error(lambda: ma.certify_transition_certificate_hardened({"epistemic_status": "KNOWN"}), "CERT_KNOWN_CITATION_MISSING", "KNOWN missing citation")
    expect_error(
        lambda: ma.certify_transition_certificate_hardened({"epistemic_status": "KNOWN", "citation": {"source": "\u200b", "reference": "R", "artifact_sha256": H1}}),
        "CERT_KNOWN_CITATION_MISSING",
        "KNOWN invisible source",
    )
    expect_error(
        lambda: ma.certify_transition_certificate_hardened({"epistemic_status": "KNOWN", "citation": {"source": "S", "reference": "R", "artifact_sha256": Z64}}),
        "CERT_KNOWN_CITATION_MALFORMED",
        "KNOWN all-zero sha256",
    )

    # MCP-GAP-01: oracles_checked type, blank, duplicate
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(oracles_checked="not-a-list")), "CERT_FIELD_TYPE_INVALID", "GAP-01 non-list oracles")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(differential_match=True, oracles_checked=["", ""])), "CERT_FIELD_TYPE_INVALID", "GAP-01b blank oracles")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(differential_match=True, oracles_checked=[None, 123])), "CERT_FIELD_TYPE_INVALID", "GAP-01c non-str oracles")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(differential_match=True, oracles_checked=["same", "same"])), "CERT_SINGLE_ORACLE_DIFFERENTIAL", "GAP-01a duplicate oracles")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(differential_match=True, oracles_checked=["a", "b"], engines_verified=["c"])), "CERT_SINGLE_ORACLE_DIFFERENTIAL", "shadowed single oracle rejected")

    # MCP-GAP-02: PROVEN skips F-04, whitespace witness, list witness floor mismatch, all-zero sha256
    expect_error(
        lambda: ma.certify_transition_certificate_hardened(
            base_verified(epistemic_status="PROVEN", exact_optimum_reached=False, witness=None, proven_floor=12, witness_cost=99)
        ),
        "CERT_UNWITNESSED_VERIFIED_OPTIMUM",
        "GAP-02a PROVEN unwitnessed rejected",
    )
    expect_error(
        lambda: ma.certify_transition_certificate_hardened(base_verified(proven_floor=3, witness="   ")),
        "CERT_UNWITNESSED_VERIFIED_OPTIMUM",
        "GAP-02b whitespace witness rejected",
    )
    expect_error(
        lambda: ma.certify_transition_certificate_hardened(base_verified(proven_floor=99, witness=["a", "b"])),
        "CERT_WITNESS_FLOOR_MISMATCH",
        "GAP-02c list witness floor mismatch",
    )
    expect_error(
        lambda: ma.certify_transition_certificate_hardened(
            {"epistemic_status": "VERIFIED", "witness_or_proof_sha256": H1, "tcb_pins": {"tcb_manifest_verified": True, "checker_sha256": Z64}}
        ),
        "CERT_TCB_MANIFEST_UNLOCKED",
        "GAP-02d all-zero checker_sha256 rejected",
    )
    expect_error(
        lambda: ma.certify_transition_certificate_hardened(
            {"epistemic_status": "VERIFIED", "witness_or_proof_sha256": Z64, "tcb_pins": {"tcb_manifest_verified": True, "checker_sha256": H1}}
        ),
        "CERT_INVALID_WITNESS_SHA256",
        "GAP-02d all-zero witness_or_proof_sha256 rejected",
    )

    # MCP-GAP-03: instance_sha256 blank/newline/mismatch, control_records coverage & fields
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(instance_sha256="", canonical_instance_sha256=H1)), "CERT_INSTANCE_DIGEST_MALFORMED", "GAP-03a blank instance_sha256")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(instance_sha256=H1 + "\n", canonical_instance_sha256=H1 + "\n")), "CERT_INSTANCE_DIGEST_MALFORMED", "GAP-03b newline instance_sha256")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(instance_sha256=H1, canonical_instance_sha256=H2)), "CERT_INSTANCE_DIGEST_MISMATCH", "Issue #14 instance mismatch")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(must_fail_controls=[])), "CERT_A6_MISSING_OR_DUPLICATE_CONTROLS", "empty controls")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(must_fail_controls=[" "])), "CERT_A6_MISSING_OR_DUPLICATE_CONTROLS", "blank control name")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(must_fail_controls=["c1", "c1"])), "CERT_A6_MISSING_OR_DUPLICATE_CONTROLS", "duplicate control name")
    expect_error(
        lambda: ma.certify_transition_certificate_hardened(
            base_verified(must_fail_controls=["c1"], control_records=({"name": "c1", "oracle_invoked": True, "unexpectedly_passed": False},))
        ),
        "CERT_FIELD_TYPE_INVALID",
        "non-list tuple control_records rejected",
    )
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(must_fail_controls=["c1"], control_records=["bad"])), "CERT_FIELD_TYPE_INVALID", "non-object control_record")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(must_fail_controls=["c1"], control_records=[{"name": 123, "oracle_invoked": True, "unexpectedly_passed": False}])), "CERT_FIELD_TYPE_INVALID", "GAP-03e non-str control name")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(must_fail_controls=["c1"], control_records=[{"name": "c1", "unexpectedly_passed": False}])), "CERT_A6_TAUTOLOGICAL_CONTROL", "GAP-03d omitted oracle_invoked")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(must_fail_controls=["c1"], control_records=[{"name": "c1", "oracle_invoked": True}])), "CERT_A6_TAUTOLOGICAL_CONTROL", "GAP-03d omitted unexpectedly_passed")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(must_fail_controls=["c1"], control_records=[{"name": "c1", "oracle_invoked": True, "unexpectedly_passed": False, "seed_equals_target": 1}])), "CERT_FIELD_TYPE_INVALID", "non-bool seed_equals_target")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(must_fail_controls=["c1"], control_records=[{"name": "c1", "oracle_invoked": True, "unexpectedly_passed": True}])), "CERT_A6_CONTROL_PASSED", "Issue #14 control passed")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(must_fail_controls=["c1"], control_records=[{"name": "c1", "oracle_invoked": False, "unexpectedly_passed": False}])), "CERT_A6_TAUTOLOGICAL_CONTROL", "tautological control")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(must_fail_controls=["c1"], control_records=[])), "CERT_A6_CONTROL_COVERAGE_INCOMPLETE", "GAP-03c empty control_records coverage")

    # Remaining F-02..F-08 rules
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(includes_hidden_state=False)), "CERT_PARTIAL_STATE_PROJECTION", "F-02 hidden state")
    expect_error(lambda: ma.certify_transition_certificate_hardened({"epistemic_status": "VERIFIED", "witness_or_proof_sha256": H1}), "CERT_TCB_MANIFEST_UNLOCKED", "F-03 missing tcb_pins")
    expect_error(lambda: ma.certify_transition_certificate_hardened({"epistemic_status": "VERIFIED", "witness_or_proof_sha256": H1, "tcb_pins": {"tcb_manifest_verified": True}}), "CERT_TCB_MANIFEST_UNLOCKED", "MCP-AUD-03c missing both checker keys")
    expect_error(lambda: ma.certify_transition_certificate_hardened({"epistemic_status": "VERIFIED", "witness_or_proof_sha256": H1, "tcb_pins": {"tcb_manifest_verified": True, "checker_sha256": "", "checker_auditor_py_sha256": H1}}), "CERT_TCB_MANIFEST_UNLOCKED", "MCP-AUD-03c blank checker_sha256 not masked by fallback")
    expect_error(lambda: ma.certify_transition_certificate_hardened({"epistemic_status": "VERIFIED", "witness_or_proof_sha256": H1, "tcb_pins": {"tcb_manifest_verified": False, "checker_sha256": H1}}), "CERT_TCB_MANIFEST_UNLOCKED", "F-03 false tcb_manifest_verified")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(truncated_by_budget=True, exact_optimum_reached=True)), "CERT_TRUNCATED_SEARCH_BUDGET", "NEON-D2 truncated")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(proven_floor=12, max_bound=10, witness="U" * 12)), "CERT_FLOOR_EXCEEDS_MAX_BOUND", "Issue #14 floor>bound")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(step_consistency_violations=1)), "CERT_STEP_INCONSISTENCY", "step inconsistency")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(proof_mode="inductive_potential", complete_space=False)), "CERT_TRUNCATED_INDUCTIVE_POTENTIAL", "F-05 truncated inductive")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(epistemic_status="PROVEN", impl_invariant_checked=False)), "CERT_IMPL_INVARIANT_SKIPPED", "F-06 impl skipped")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(caller_bounds_verified=False)), "CERT_UNVERIFIED_CALLER_INFLATION", "F-07 caller inflation")
    expect_error(lambda: ma.certify_transition_certificate_hardened(base_verified(), registered_artifact_digests=frozenset({H2})), "CERT_UNREGISTERED_WITNESS_DIGEST", "F-08 unregistered digest")


def test_pillar3_portfolio_sandbox_and_lp() -> None:
    # MCP-GAP-05: sandbox key
    check(ma.validate_sandbox_global_key("bound_k") == "bound_k", "valid sandbox key")
    expect_error(lambda: ma.validate_sandbox_global_key("foo\n"), "ERR_INVALID_SANDBOX_GLOBAL_KEY", "GAP-05 trailing newline rejected")
    expect_error(lambda: ma.validate_sandbox_global_key(123), "ERR_INVALID_SANDBOX_GLOBAL_KEY", "non-str key rejected")

    # MCP-GAP-04 + MCP-AUD-02: portfolio bounds (incl. exact boundaries shortest_known==live_record & proven_floor==live_record)
    res_unreg = ma.certify_portfolio_bounds_hardened(
        [
            {"id": "p1", "proven_floor": 5, "shortest_known": 6, "live_record": 6, "epistemic_status": "CONJECTURE"},
            {"id": "p2", "proven_floor": 10, "live_record": 10, "epistemic_status": "CONJECTURE"},
        ]
    )
    check(res_unreg["items"][0]["epistemic_status"] == "UNVERIFIED_CALLER_BOUNDS", "unregistered conjecture ok")
    expect_error(lambda: ma.certify_portfolio_bounds_hardened([], registered_verified_ids=frozenset()), "CERT_PORTFOLIO_EMPTY", "GAP-04b empty portfolio")
    expect_error(lambda: ma.certify_portfolio_bounds_hardened([{"id": "x"}], registered_verified_ids=frozenset({1})), "ERR_INVALID_REGISTRY", "bad registry type")  # type: ignore[arg-type]
    expect_error(lambda: ma.certify_portfolio_bounds_hardened(["bad"]), "CERT_FIELD_TYPE_INVALID", "non-mapping row")
    expect_error(lambda: ma.certify_portfolio_bounds_hardened([{"id": ""}]), "CERT_FIELD_TYPE_INVALID", "blank id")
    expect_error(lambda: ma.certify_portfolio_bounds_hardened([{"id": "x", "proven_floor": float(109) / 10, "shortest_known": float(101) / 10}]), "ERR_FLOAT_FORBIDDEN", "GAP-04a float 10.9>10.1 rejected")
    expect_error(lambda: ma.certify_portfolio_bounds_hardened([{"id": "x", "proven_floor": "5\n"}]), "ERR_INVALID_COUNT", "GAP-04c newline string rejected")
    expect_error(lambda: ma.certify_portfolio_bounds_hardened([{"id": "x", "proven_floor": 11, "shortest_known": 10}]), "CERT_F07_INCONSISTENT_PORTFOLIO_BOUNDS", "floor > shortest_known")
    expect_error(lambda: ma.certify_portfolio_bounds_hardened([{"id": "x", "shortest_known": 11, "live_record": 10}]), "CERT_F07_INCONSISTENT_PORTFOLIO_BOUNDS", "shortest_known > live_record")
    expect_error(lambda: ma.certify_portfolio_bounds_hardened([{"id": "x", "proven_floor": 20, "live_record": 10}], registered_verified_ids=frozenset({"x"})), "CERT_F07_INCONSISTENT_PORTFOLIO_BOUNDS", "MCP-AUD-02 floor > live_record when shortest_known omitted")
    expect_error(lambda: ma.certify_portfolio_bounds_hardened([{"id": "x", "epistemic_status": 1}]), "CERT_FIELD_TYPE_INVALID", "non-str row status")
    expect_error(lambda: ma.certify_portfolio_bounds_hardened([{"id": "x", "epistemic_status": "VERIFIED"}]), "CERT_F07_UNVERIFIED_CALLER_BOUNDS", "unregistered VERIFIED")

    # MCP-GAP-06: rational LP certifier (bounds & infeasible)
    expect_error(lambda: ma.certify_rational_lp_hardened([]), "LP_CERT_NOT_AN_OBJECT", "GAP-06b non-object LP")
    expect_error(lambda: ma.certify_rational_lp_hardened({"mode": "bounds", "A": [[float(3) / 2]], "b": [1], "y": [1], "c": [2], "claimed_lower_bound": 1}), "ERR_FLOAT_FORBIDDEN", "float in LP cert rejected")
    expect_error(lambda: ma.certify_rational_lp_hardened({"mode": 123}), "LP_CERT_MALFORMED", "non-str mode")
    expect_error(lambda: ma.certify_rational_lp_hardened({"mode": "weird"}), "LP_CERT_UNSUPPORTED_MODE", "unsupported mode")
    expect_error(
        lambda: ma.certify_rational_lp_hardened({"mode": "bounds", "A": [[1]], "b": (1,), "y": (1,), "c": [2], "claimed_lower_bound": 1}),
        "LP_CERT_MALFORMED",
        "non-list tuple b/y rejected",
    )
    expect_error(lambda: ma.certify_rational_lp_hardened({"mode": "bounds", "A": [], "b": [], "y": []}), "LP_CERT_EMPTY_SYSTEM", "GAP-06a empty A")
    expect_error(lambda: ma.certify_rational_lp_hardened({"mode": "bounds", "A": ["bad"], "b": [1], "y": [1]}), "LP_CERT_MALFORMED", "non-list row")
    expect_error(lambda: ma.certify_rational_lp_hardened({"mode": "bounds", "A": [[]], "b": [1], "y": [1]}), "LP_CERT_EMPTY_SYSTEM", "0-col A")
    expect_error(lambda: ma.certify_rational_lp_hardened({"mode": "bounds", "A": [[1, 2]], "b": [1, 2], "y": [1]}), "LP_CERT_DIMENSION_MISMATCH", "b dim mismatch")
    expect_error(lambda: ma.certify_rational_lp_hardened({"mode": "bounds", "A": [[1]], "b": [1], "y": [-1]}), "LP_DUAL_NEGATIVE_MULTIPLIER", "neg dual y")
    expect_error(lambda: ma.certify_rational_lp_hardened({"mode": "bounds", "A": [[1]], "b": [1], "y": [1], "c": "bad", "claimed_lower_bound": 1}), "LP_CERT_MALFORMED", "non-list c")
    expect_error(lambda: ma.certify_rational_lp_hardened({"mode": "bounds", "A": [[1, 2]], "b": [1], "y": [1], "c": [1], "claimed_lower_bound": 1}), "LP_CERT_DIMENSION_MISMATCH", "c len mismatch")
    expect_error(lambda: ma.certify_rational_lp_hardened({"mode": "bounds", "A": [[5]], "b": [1], "y": [1], "c": [2], "claimed_lower_bound": 1}), "LP_DUAL_INFEASIBLE_COLUMN", "y^T A > c")
    expect_error(lambda: ma.certify_rational_lp_hardened({"mode": "bounds", "A": [[1]], "b": [1], "y": [1], "c": [2], "claimed_lower_bound": 2}), "LP_DUAL_OBJECTIVE_BELOW_CLAIM", "y^T b < lb")
    expect_error(lambda: ma.certify_rational_lp_hardened({"mode": "infeasible", "A": [[1]], "b": [1], "y": [1]}), "LP_FARKAS_POSITIVE_COLUMN", "Farkas y^T A > 0")
    expect_error(lambda: ma.certify_rational_lp_hardened({"mode": "infeasible", "A": [[-1]], "b": [0], "y": [1]}), "LP_FARKAS_NONPOSITIVE_WITNESS", "Farkas y^T b <= 0")


def test_pillar4_issue12_gap_and_policy() -> None:
    rows = [
        {"family": "A", "inference_certified": True, "passed": True, "turns_used": 1},
        {"family": "B", "inference_certified": False, "passed": True, "turns_used": 2},
        {"family": "C", "inference_certified": True, "passed": False, "turns_used": 1},
    ]
    rep = ma.summarize_oracle_grader_gap(rows)
    check(rep["totals"]["oracle_passes"] == 2 and rep["totals"]["grader_rejects_among_oracle_passes"] == 1, "totals exact")
    check(rep["totals"]["grader_without_oracle_passes"] == 1 and rep["totals"]["premature_turn1_stops"] == 1, "grader-without-oracle & turn1 exact")
    check(rep["by_family"]["B"]["false_pass_rate_frac"] is None, "0 oracle passes -> None rate")

    expect_error(lambda: ma.summarize_oracle_grader_gap(rows, oracle_version=" "), "ERR_INVALID_ORACLE_VERSION", "blank version")
    expect_error(lambda: ma.summarize_oracle_grader_gap([]), "ERR_EMPTY_RESULTS", "empty results")
    expect_error(lambda: ma.summarize_oracle_grader_gap([{"family": "A", "inference_certified": True, "passed": True, "turns_used": 1, "extra": float(1)}]), "ERR_FLOAT_FORBIDDEN", "float in gap results rejected")
    expect_error(lambda: ma.summarize_oracle_grader_gap(["bad"]), "ERR_INVALID_RESULT_ROW", "non-mapping row")
    expect_error(lambda: ma.summarize_oracle_grader_gap([{"family": "Z", "inference_certified": False, "passed": False, "turns_used": 1}]), "ERR_INVALID_FAMILY", "bad family")
    expect_error(lambda: ma.summarize_oracle_grader_gap([{"family": "A", "inference_certified": False, "passed": False, "turns_used": 0}]), "ERR_INVALID_TURNS_USED", "0 turns")

    # Early-stop eligibility gate
    d_under = ma.certify_early_stop_decision(family="A", oracle_epistemic_status="PROVEN", oracle_passes=0, grader_rejects_among_oracle_passes=0, min_oracle_passes=1)
    check(d_under["allow_early_stop"] is False and d_under["reason"] == "UNMEASURED_OR_UNDERPOWERED_ORACLE_GAP", "underpowered blocked")
    d_sub = ma.certify_early_stop_decision(family="B", oracle_epistemic_status="LINT_PASS", oracle_passes=9, grader_rejects_among_oracle_passes=0)
    check(d_sub["allow_early_stop"] is False and d_sub["reason"] == "A7_SUBTIER_EARLY_STOP_FORBIDDEN", "LINT_PASS blocked even at 0 rejects")
    d_noncert = ma.certify_early_stop_decision(family="A", oracle_epistemic_status="REJECTED", oracle_passes=5, grader_rejects_among_oracle_passes=0)
    check(d_noncert["allow_early_stop"] is False and d_noncert["reason"] == "NON_CERTIFYING_ORACLE_STATUS", "REJECTED status cannot early stop")
    d_ok = ma.certify_early_stop_decision(family="D", oracle_epistemic_status="PROVEN", oracle_passes=20, grader_rejects_among_oracle_passes=1, max_false_pass_rate=Fraction(1, 20))
    check(d_ok["allow_early_stop"] is True and d_ok["reason"] == "ELIGIBLE", "exact boundary 1/20 <= 1/20 eligible")
    d_fail = ma.certify_early_stop_decision(family="C", oracle_epistemic_status="VERIFIED", oracle_passes=19, grader_rejects_among_oracle_passes=1, max_false_pass_rate=Fraction(1, 20))
    check(d_fail["allow_early_stop"] is False and d_fail["reason"] == "ORACLE_GAP_EXCEEDS_THRESHOLD", "1/19 > 1/20 blocked")

    expect_error(lambda: ma.certify_early_stop_decision(family="X", oracle_epistemic_status="PROVEN", oracle_passes=1, grader_rejects_among_oracle_passes=0), "ERR_INVALID_FAMILY", "bad family")
    expect_error(lambda: ma.certify_early_stop_decision(family="A", oracle_epistemic_status="INVENTED", oracle_passes=1, grader_rejects_among_oracle_passes=0), "ERR_INVALID_STATUS", "unrecognized status rejected")
    expect_error(lambda: ma.certify_early_stop_decision(family="A", oracle_epistemic_status="PROVEN", oracle_passes=2, grader_rejects_among_oracle_passes=3), "ERR_REJECTS_EXCEED_PASSES", "rejects > passes")
    expect_error(lambda: ma.certify_early_stop_decision(family="A", oracle_epistemic_status="PROVEN", oracle_passes=2, grader_rejects_among_oracle_passes=0, max_false_pass_rate=Fraction(2, 1)), "ERR_INVALID_THRESHOLD", "threshold > 1")
    expect_error(lambda: ma.certify_early_stop_decision(family="A", oracle_epistemic_status="PROVEN", oracle_passes=2, grader_rejects_among_oracle_passes=0, min_oracle_passes=0), "ERR_INVALID_MIN_PASSES", "min_oracle_passes < 1")


def test_cli_and_determinism() -> None:
    b1 = io.StringIO()
    with redirect_stdout(b1):
        rc1 = ma.main(["--standalone"])
    b2 = io.StringIO()
    with redirect_stdout(b2):
        rc2 = ma.main(["--standalone"])
    check(rc1 == 0 and rc2 == 0 and b1.getvalue() == b2.getvalue(), "--standalone deterministic")
    cert = json.loads(b1.getvalue())
    check(cert["all_pillars_verified"] is True and cert["audit_id"] == "AUDIT-089", "standalone cert ok")
    check(cert["live_integrity_verification"]["mode"] == "standalone", "standalone mode recorded")
    claimed = cert.pop("canonical_sha256")
    recomp = hashlib.sha256(json.dumps(cert, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()
    check(claimed == recomp, "standalone canonical_sha256 exact")

    # Live check when running inside staged workspace
    work_root = Path(__file__).resolve().parents[1]
    if (work_root / "staging" / "portals" / "issue_12.json").is_file() and (work_root / "staging" / "mcproof" / ".git").exists():
        bl = io.StringIO()
        with redirect_stdout(bl):
            rcl = ma.main([])
        check(rcl == 0, "live main returns 0")
        lcert = json.loads(bl.getvalue())
        check(lcert["live_integrity_verification"]["mode"] == "live", "live mode recorded")
        check(lcert["live_integrity_verification"]["portal_files_verified"] == 16, "16/16 portals verified")
        check(lcert["live_integrity_verification"]["patch_files_verified"] == 2, "2/2 patches verified")
        check(lcert["live_integrity_verification"]["git_commits_verified"] == 8, "8/8 commits verified")
        check(lcert["all_pillars_verified"] is True, "live all_pillars_verified True")


def main() -> int:
    test_primitives_and_manifest_verifiers()
    test_pillar2_transition_cert_all_rules_and_mcp_gaps()
    test_pillar3_portfolio_sandbox_and_lp()
    test_pillar4_issue12_gap_and_policy()
    test_cli_and_determinism()
    sys.stdout.write("ALL_AUDIT089_R5_TESTS_PASSED\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
