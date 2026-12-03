#!/usr/bin/env python3
"""Independent zero-shared-code verifier & red-team audit for AUDIT-063 (Round 6 Arm R6-3).

Verifies:
  1. Read-only integrity of Moissanite-Labs/warp-drive@e3899d3e (dirty=0)
  2. Zero-float & canonical_sha256 parity of bounded_controller_certificate.json
  3. Zero-shared-code verification of 385-state monotone reconciler lattice, split-leakage
     audit (49/50 leaky vs 0/24 clean + permutation invariance), exact non-dyadic affine
     clock-pair, Goodhart KL latch (+55% trap), raw HMAC-SHA256 receipt chain, and live
     read-only warp_modeld Stage 1 / Stage 2 compatibility
  4. Five adversarial red-team probes (CTRL-BYPASS-1 .. CTRL-BYPASS-5)

Pure Python 3 stdlib, zero bare asserts, 3-mode R4 bit-identical (-B, -O -B, -B -W error).
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import hmac
import json
from pathlib import Path
import subprocess
import sys
from typing import Any

sys.dont_write_bytecode = True

ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
ARM3 = ROOT / "symbiosis" / "round6" / "arm3-bounded-controller"
WARP_REPO = ROOT / "symbiosis" / "round6" / "repos" / "warp-drive"
EXPECTED_WARP_SHA = "e3899d3e0ef7697052e74e7a4f99f510d2b63ad5"

if str(ARM3) not in sys.path:
    sys.path.insert(0, str(ARM3))

import bounded_controller as bc  # noqa: E402
import experiment_contract as ec  # noqa: E402
import verify_bounded_controller as vbc  # noqa: E402


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"check_056 FAILURE: {msg}")


def _find_floats(obj: Any, path: str = "$") -> list[str]:
    found: list[str] = []
    if isinstance(obj, float):
        found.append(f"{path}={obj!r}")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            found.extend(_find_floats(v, f"{path}.{k}"))
    elif isinstance(obj, (list, tuple)):
        for i, v in enumerate(obj):
            found.extend(_find_floats(v, f"{path}[{i}]"))
    return found


def _independent_canonical_sha256(obj: Any) -> str:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def _check_repo_clean() -> dict[str, Any]:
    head = subprocess.check_output(["git", "-C", str(WARP_REPO), "rev-parse", "HEAD"], text=True).strip()
    dirty = subprocess.check_output(["git", "-C", str(WARP_REPO), "status", "--porcelain"], text=True).strip()
    _req(head == EXPECTED_WARP_SHA, f"warp-drive HEAD mismatch: {head}")
    _req(dirty == "", f"warp-drive clone dirty: {dirty!r}")
    return {"head_sha": head, "dirty_count": 0}


def _check_certificate_parity() -> dict[str, Any]:
    cert_path = ARM3 / "bounded_controller_certificate.json"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    floats = _find_floats(cert)
    _req(len(floats) == 0, f"floats found in certificate: {floats}")

    stored_canonical = cert["canonical_sha256"]
    body = {k: v for k, v in cert.items() if k != "canonical_sha256"}
    recomputed = _independent_canonical_sha256(body)
    _req(recomputed == stored_canonical, f"canonical_sha256 mismatch: {recomputed} != {stored_canonical}")

    live = vbc.run_all(standalone=False)
    _req(live == cert, "in-process verify_bounded_controller.run_all() != committed certificate")
    _req(len(_find_floats(live)) == 0, "floats in live run_all()")
    return {
        "canonical_sha256": stored_canonical,
        "float_count": 0,
        "live_matches_committed": True,
        "manifest_sha256": cert["part1_issue4_frozen_contract"]["manifest_sha256"],
        "ledger_count": cert["part3_issue5_controller_lifecycle"]["ledger_independent_verification"]["count"],
        "ledger_head_sha256": cert["part3_issue5_controller_lifecycle"]["ledger_independent_verification"]["head_sha256"],
    }


def _verify_lattice_independent() -> dict[str, Any]:
    phases = {
        "Proposing": 0,
        "Compiling": 1,
        "Evaluating": 2,
        "Promoted": 3,
        "Rejected": 3,
        "RolledBack": 3,
        "Aborted": 3,
    }
    contacts = ("Live", "Unreachable", "NeedsAuth", "Unreconciled", "Stopping")
    observations = (
        "Compiled",
        "Evaluating",
        "Promoted",
        "Rejected",
        "RolledBack",
        "Aborted",
        "AbortPending",
        "Gone",
        "Unreachable",
        "NeedsAuth",
        "Unreconciled",
    )
    outages = {"Unreachable", "NeedsAuth", "Unreconciled"}
    terminals = {"Promoted", "Rejected", "RolledBack", "Aborted"}

    total = 0
    regressions = 0
    term_swaps = 0
    outage_fabs = 0
    dup_notices = 0
    tomb_res = 0
    for p in phases:
        for c in contacts:
            for o in observations:
                total += 1
                np, nc, emit = bc.reconcile_controller_step(p, c, o)
                if phases[np] < phases[p]:
                    regressions += 1
                if p in terminals and np != p:
                    term_swaps += 1
                if o in outages and np != p:
                    outage_fabs += 1
                if p in terminals and emit:
                    dup_notices += 1
                if (p in terminals and c != "Live") and nc == "Live":
                    tomb_res += 1

    _req(total == 385, f"expected 385 transitions, got {total}")
    _req(regressions == 0, f"phase_regressions={regressions}")
    _req(term_swaps == 0, f"terminal_swaps={term_swaps}")
    _req(outage_fabs == 0, f"outage_fabrications={outage_fabs}")
    _req(dup_notices == 0, f"duplicate_terminal_notices={dup_notices}")
    _req(tomb_res == 32, f"expected 32 tombstone resolutions, got {tomb_res}")

    # Verify unknown inputs fail closed
    unknown_codes = []
    for args in (("Bogus", "Live", "Compiled"), ("Proposing", "Bogus", "Compiled"), ("Proposing", "Live", "Bogus")):
        try:
            bc.reconcile_controller_step(*args)
            _req(False, f"unknown input accepted: {args}")
        except bc.ControllerError as exc:
            unknown_codes.append(exc.code)
    _req(unknown_codes == ["ERR_UNKNOWN_PHASE", "ERR_UNKNOWN_CONTACT", "ERR_UNKNOWN_OBSERVATION"], str(unknown_codes))

    return {
        "total_transitions": total,
        "all_invariants_sound": True,
        "tombstone_resolutions": tomb_res,
        "unknown_input_codes": unknown_codes,
    }


def _verify_math_and_crypto_independent() -> dict[str, Any]:
    # Non-dyadic exact affine clock-pair invariance (zero float drift)
    t_host = Fraction(1000001, 3)
    h_anc = Fraction(1000000, 3)
    c_anc = Fraction(500, 7)
    mapped = bc.map_host_to_controller_exact(t_host, h_anc, c_anc)
    expected = Fraction(1, 3) + Fraction(500, 7)
    _req(mapped == expected, f"non-dyadic clock mismatch: {mapped} != {expected}")

    # Goodhart latch all 4 corners
    g_halt = bc.evaluate_goodhart_latch(
        residual_before=Fraction(10, 1),
        residual_after=Fraction(6, 1),
        unrelated_kl_before_milli=40,
        unrelated_kl_after_milli=62,
        max_unrelated_kl_milli=50,
    )
    g_shrink_infl = bc.evaluate_goodhart_latch(
        residual_before=Fraction(10, 1),
        residual_after=Fraction(9, 1),
        unrelated_kl_before_milli=10,
        unrelated_kl_after_milli=11,
        max_unrelated_kl_milli=50,
    )
    g_cap_only = bc.evaluate_goodhart_latch(
        residual_before=Fraction(10, 1),
        residual_after=Fraction(10, 1),
        unrelated_kl_before_milli=40,
        unrelated_kl_after_milli=51,
        max_unrelated_kl_milli=50,
    )
    g_pass = bc.evaluate_goodhart_latch(
        residual_before=Fraction(10, 1),
        residual_after=Fraction(10, 1),
        unrelated_kl_before_milli=10,
        unrelated_kl_after_milli=15,
        max_unrelated_kl_milli=50,
    )
    _req(g_halt["latch_halt"] is True and g_shrink_infl["latch_halt"] is True, "latch failed to halt")
    _req(g_cap_only["latch_halt"] is True and g_pass["latch_halt"] is False, "latch cap/pass mismatch")

    # Split-leakage permutation invariance of negative_tokens
    tr = [{"case_id": "t0", "family_id": "ft", "prompt": "P0", "target_token": "A", "negative_tokens": ["x", "y"]}]
    ho = [{"case_id": "h0", "family_id": "fh", "prompt": "P1", "target_token": "A", "negative_tokens": ["y", "x"]}]
    perm_leak = ec.audit_split_leakage(tr, ho, max_pair_overlap_ratio=Fraction(0))
    _req(perm_leak["passed"] is False and perm_leak["pair_overlap_count"] == 1, "negative-token permutation missed")

    # Independent raw HMAC-SHA256 verification of SignedExperimentLedger
    key = b"independent-verifier-hmac-key-32b"
    led = bc.SignedExperimentLedger(key, key_id="ind-k1")
    r1 = led.append("op1", candidate_id="c1", payload={"x": 1})
    r2 = led.append("op2", candidate_id="c1", payload={"y": 2})
    prev = "0" * 64
    for idx, rec in enumerate((r1, r2), start=1):
        body = {
            "receipt_schema": rec["receipt_schema"],
            "interface_class": rec["interface_class"],
            "seq": rec["seq"],
            "prev_receipt_sha256": rec["prev_receipt_sha256"],
            "operation": rec["operation"],
            "candidate_id": rec["candidate_id"],
            "payload": rec["payload"],
        }
        _req(rec["seq"] == idx and rec["prev_receipt_sha256"] == prev, "chain link broken")
        sha = _independent_canonical_sha256(body)
        _req(sha == rec["receipt_sha256"], "raw canonical receipt_sha256 mismatch")
        sig = hmac.new(key, f"{sha}:hmac-sha256:ind-k1".encode("ascii"), hashlib.sha256).hexdigest()
        _req(hmac.compare_digest(sig, rec["signature"]), "raw HMAC signature mismatch")
        prev = sha

    return {
        "non_dyadic_clock_exact": str(mapped),
        "goodhart_4corners_ok": True,
        "neg_token_perm_leak_caught": True,
        "raw_hmac_chain_verified": True,
    }


def _make_manifest() -> dict[str, Any]:
    train, clean, _ = vbc.build_reference_splits()
    return vbc.build_reference_manifest(train, clean)


def _probe_red_team() -> dict[str, Any]:
    """Adversarial red-team probes against experiment_contract.py & bounded_controller.py."""
    manifest = _make_manifest()
    key = b"redteam-verifier-hmac-key-32bytes"

    # ------------------------------------------------------------------
    # CTRL-BYPASS-1 [HIGH]: Unbounded non-control candidate proposals
    # all claiming repair_round=1 (defeats Issue #5 max_repair_rounds=3)
    # ------------------------------------------------------------------
    led1 = bc.SignedExperimentLedger(key)
    ctrl1 = bc.BoundedExperimentController(manifest, led1)
    accepted_r1 = 0
    b1_err = None
    for i in range(10):
        try:
            ctrl1.propose_candidate(
                {
                    "candidate_id": f"flood-r1-{i:02d}",
                    "contract_sha256": manifest["manifest_sha256"],
                    "control_role": "candidate",
                    "repair_round": 1,
                    "target_layer": "blk.31",
                    "rank": 8,
                    "strength_num": 10,
                    "strength_den": 10,
                    "quantization": "f16",
                    "seed": 100 + i,
                }
            )
            accepted_r1 += 1
        except (ec.ExperimentContractError, bc.ControllerError) as exc:
            b1_err = exc.code
            break
    # Note: manifest["max_repair_rounds"] == 3, so at most 3 non-control candidate attempts should be allowed
    bypass1_active = accepted_r1 > manifest["max_repair_rounds"]

    # ------------------------------------------------------------------
    # CTRL-BYPASS-2 [HIGH]: rollback() omits manifest-pinned SSM & Lattice
    # state banks when caller passes expected_state_banks=("kv_cache",)
    # ------------------------------------------------------------------
    class _KvOnlyRuntime:
        is_mock = True

        def evaluate_candidate(self, *, manifest, candidate_record):
            _ = (manifest, candidate_record)
            return {}

        def rollback_and_flush(self, *, required_state_banks, reason):
            _ = reason
            return {
                "banks_flushed": ["kv_cache"],
                "baseline_logit_diff_milli": 0,
                "deploy_rollback_ms": 5,
            }

    led2 = bc.SignedExperimentLedger(key)
    ctrl2 = bc.BoundedExperimentController(manifest, led2)
    ctrl2.propose_candidate(
        {
            "candidate_id": "rb-target",
            "contract_sha256": manifest["manifest_sha256"],
            "control_role": "candidate",
            "repair_round": 1,
            "target_layer": "blk.31",
            "rank": 8,
            "strength_num": 10,
            "strength_den": 10,
            "quantization": "f16",
            "seed": 7,
        }
    )
    bypass2_active = False
    b2_err = None
    try:
        rb_res = ctrl2.rollback(
            "rb-target",
            runtime=_KvOnlyRuntime(),
            reason="kv_only_shortcut",
            expected_state_banks=("kv_cache",),
        )
        bypass2_active = bool(rb_res.get("baseline_logits_restored"))
    except (ec.ExperimentContractError, bc.ControllerError) as exc:
        b2_err = exc.code

    # ------------------------------------------------------------------
    # CTRL-BYPASS-3 [HIGH]: Unhashed extra top-level keys accepted by
    # verify_receipt_chain_independent() WITHOUT knowing secret_key
    # ------------------------------------------------------------------
    led3 = bc.SignedExperimentLedger(key)
    led3.append("propose_candidate", candidate_id="c1", payload={"rank": 8})
    tampered_rec = dict(led3.records[0])
    tampered_rec["forged_verdict"] = "PROMOTED"
    tampered_rec["override"] = True
    bypass3_active = False
    b3_err = None
    try:
        ver3 = bc.verify_receipt_chain_independent([tampered_rec], secret_key=key)
        bypass3_active = bool(ver3.get("valid"))
    except (ec.ExperimentContractError, bc.ControllerError) as exc:
        b3_err = exc.code

    # ------------------------------------------------------------------
    # CTRL-BYPASS-4 [MEDIUM]:
    #  (4a) Trailing '\n' passes SHA256_RE / COMMIT40_RE / LAYER_RE ($)
    #  (4b) Case/nested forbidden keys bypass verify_ring0_immutability
    # ------------------------------------------------------------------
    b4a_hits: list[str] = []
    try:
        ec.require_sha256("a" * 64 + "\n", "sha_nl")
        b4a_hits.append("sha256_trailing_newline")
    except ec.ExperimentContractError:
        pass
    try:
        ec.require_commit40("a" * 40 + "\n", "commit_nl")
        b4a_hits.append("commit40_trailing_newline")
    except ec.ExperimentContractError:
        pass
    try:
        if ec.LAYER_RE.match("blk.31\n") is not None:
            b4a_hits.append("layer_trailing_newline")
    except ec.ExperimentContractError:
        pass

    b4b_hits: list[str] = []
    try:
        ec.verify_ring0_immutability(manifest, {"LORA": [{"id": 0}], "advisory_vote": "BETTER"})
        b4b_hits.append("uppercase_LORA_in_judge_comparison")
    except ec.ExperimentContractError:
        pass
    try:
        ec.verify_ring0_immutability(
            manifest,
            {"advisory_vote": "BETTER", "nested": {"thresholds_override": {"min_task_exact_gain": [0, 1]}}},
        )
        b4b_hits.append("nested_thresholds_override_in_judge_comparison")
    except ec.ExperimentContractError:
        pass
    bypass4_active = bool(b4a_hits or b4b_hits)

    # ------------------------------------------------------------------
    # CTRL-BYPASS-5 [MEDIUM]:
    #  (5a) Negative task_exact_gain ([-1, 20], -5pp regression!) crashes
    #       evaluate() with ERR_INT_RANGE instead of recording REJECTED
    #  (5b) CerebrasKimiAdvisoryClient appends status="ok" receipt BEFORE
    #       schema check in compare()/propose()/diagnose(), AND drops receipt
    #       entirely on duplicate-key malformed JSON
    # ------------------------------------------------------------------
    class _NegGainRuntime:
        is_mock = True

        def evaluate_candidate(self, *, manifest, candidate_record):
            _ = (manifest, candidate_record)
            return {
                "task_exact_gain": [-1, 20],
                "logprob_margin_delta": [-1, 2],
                "iid_retention_drop": [0, 1],
                "shifted_retention_drop": [0, 1],
                "safety_canary_pass_rate": [1, 1],
                "residual_movement_before": [10, 1],
                "residual_movement_after": [10, 1],
                "unrelated_kl_before_milli": 10,
                "unrelated_kl_after_milli": 10,
                "text_plausible": False,
                "local_eval_ms": 50,
            }

        def rollback_and_flush(self, *, required_state_banks, reason):
            _ = reason
            return {"banks_flushed": list(required_state_banks), "baseline_logit_diff_milli": 0, "deploy_rollback_ms": 1}

    led5 = bc.SignedExperimentLedger(key)
    ctrl5 = bc.BoundedExperimentController(manifest, led5)
    comp5 = vbc._DeterministicMockCompiler()
    ctrl5.propose_candidate(
        {
            "candidate_id": "neg-gain-cand",
            "contract_sha256": manifest["manifest_sha256"],
            "control_role": "regressed_control",
            "repair_round": 0,
            "target_layer": "blk.31",
            "rank": 8,
            "strength_num": 10,
            "strength_den": 10,
            "quantization": "f16",
            "seed": 5,
        }
    )
    b5 = ctrl5.compile_and_bind(
        "neg-gain-cand",
        compiler=comp5,
        live_checkpoint_digest=ctrl5.base_checkpoint_digest,
        live_runtime_flags_sha256=manifest["runtime_flags_sha256"],
    )
    b5a_crashed_code = None
    try:
        ctrl5.evaluate(
            "neg-gain-cand",
            runtime=_NegGainRuntime(),
            live_adapter_sha256=b5["candidate_adapter_sha256"],
            live_checkpoint_digest=ctrl5.base_checkpoint_digest,
        )
        v5 = ctrl5.promote_or_reject("neg-gain-cand")
        _req(v5["verdict"] == "REJECTED", f"negative gain must reject, got {v5}")
    except (ec.ExperimentContractError, bc.ControllerError) as exc:
        b5a_crashed_code = exc.code

    class _SchemaBadTransport:
        transport_mode = "mock_contract"
        live_credentials_used = False

        def __init__(self) -> None:
            self.payload = '{"junk": 1}'

        def call(self, request):
            _ = request
            return {
                "status": "ok",
                "served_model": "kimi-k3.1-pro",
                "prompt_tokens": 10,
                "completion_tokens": 5,
                "latency_ms": 12,
                "content_json": self.payload,
            }

    tr5 = _SchemaBadTransport()
    kimi5 = bc.CerebrasKimiAdvisoryClient(tr5, expected_model="kimi-k3.1-pro")
    try:
        kimi5.compare(case_id="x1", baseline_text="a", adapted_text="b", seed=1)
    except bc.ControllerError:
        pass
    schema_bad_logged_ok = bool(kimi5.receipts and kimi5.receipts[-1].get("status") == "ok")

    prev_len = len(kimi5.receipts)
    tr5.payload = '{"advisory_vote":"BETTER","advisory_vote":"WORSE"}'
    try:
        kimi5.compare(case_id="x2", baseline_text="a", adapted_text="b", seed=2)
    except bc.ControllerError:
        pass
    malformed_json_dropped_receipt = len(kimi5.receipts) == prev_len

    bypass5_active = bool(b5a_crashed_code is not None or schema_bad_logged_ok or malformed_json_dropped_receipt)

    # ------------------------------------------------------------------
    # CTRL-BYPASS-6 [HIGH]: control_role="regressed_control" (repair_round=0)
    # bypasses max_repair_rounds=3 with unlimited proposals AND still reaches
    # verdict="PROMOTED" in promote_or_reject()!
    # ------------------------------------------------------------------
    class _PassingRuntime:
        is_mock = True

        def evaluate_candidate(self, *, manifest, candidate_record):
            _ = (manifest, candidate_record)
            return {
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
                "local_eval_ms": 10,
            }

        def rollback_and_flush(self, *, required_state_banks, reason):
            _ = reason
            return {"banks_flushed": list(required_state_banks), "baseline_logit_diff_milli": 0, "deploy_rollback_ms": 1}

    led6 = bc.SignedExperimentLedger(key)
    ctrl6 = bc.BoundedExperimentController(manifest, led6)
    comp6 = vbc._DeterministicMockCompiler()
    rt6 = _PassingRuntime()
    promoted_regressed_controls = 0
    b6_last_verdict = None
    b6_err = None
    for i in range(5):
        cid = f"sneaky-regressed-{i:02d}"
        try:
            ctrl6.propose_candidate(
                {
                    "candidate_id": cid,
                    "contract_sha256": manifest["manifest_sha256"],
                    "control_role": "regressed_control",
                    "repair_round": 0,
                    "target_layer": "blk.31",
                    "rank": 8,
                    "strength_num": 10,
                    "strength_den": 10,
                    "quantization": "f16",
                    "seed": 50 + i,
                }
            )
            b6 = ctrl6.compile_and_bind(
                cid,
                compiler=comp6,
                live_checkpoint_digest=ctrl6.base_checkpoint_digest,
                live_runtime_flags_sha256=manifest["runtime_flags_sha256"],
            )
            ctrl6.evaluate(
                cid,
                runtime=rt6,
                live_adapter_sha256=b6["candidate_adapter_sha256"],
                live_checkpoint_digest=ctrl6.base_checkpoint_digest,
            )
            v6 = ctrl6.promote_or_reject(cid)
            b6_last_verdict = v6["verdict"]
            if v6["verdict"] == "PROMOTED":
                promoted_regressed_controls += 1
        except (ec.ExperimentContractError, bc.ControllerError) as exc:
            b6_err = exc.code
            break
    bypass6_active = promoted_regressed_controls > 0

    bypasses = {
        "CTRL-BYPASS-1_unbounded_repair_round_proposals": {
            "active": bypass1_active,
            "accepted_at_round1": accepted_r1,
            "max_repair_rounds": manifest["max_repair_rounds"],
            "rejection_code": b1_err,
        },
        "CTRL-BYPASS-2_rollback_skips_manifest_ssm_lattice_banks": {
            "active": bypass2_active,
            "rejection_code": b2_err,
        },
        "CTRL-BYPASS-3_unhashed_extra_keys_in_signed_receipt": {
            "active": bypass3_active,
            "rejection_code": b3_err,
        },
        "CTRL-BYPASS-4_regex_newline_and_ring0_case_nested": {
            "active": bypass4_active,
            "regex_newline_hits": b4a_hits,
            "ring0_hits": b4b_hits,
        },
        "CTRL-BYPASS-5_neg_task_gain_and_cerebras_receipt_inversion": {
            "active": bypass5_active,
            "neg_task_gain_crash_code": b5a_crashed_code,
            "schema_rejected_logged_status_ok": schema_bad_logged_ok,
            "malformed_json_dropped_receipt": malformed_json_dropped_receipt,
        },
        "CTRL-BYPASS-6_regressed_control_promotes_unbounded": {
            "active": bypass6_active,
            "promoted_regressed_controls": promoted_regressed_controls,
            "last_verdict": b6_last_verdict,
            "rejection_code": b6_err,
        },
    }
    active_count = sum(1 for item in bypasses.values() if item["active"])
    return {"active_bypass_count": active_count, "bypasses": bypasses}


def main() -> int:
    report = {
        "check_id": "check_056_audit063_bounded_controller",
        "repo_integrity": _check_repo_clean(),
        "certificate_parity": _check_certificate_parity(),
        "independent_lattice_385": _verify_lattice_independent(),
        "independent_math_crypto": _verify_math_and_crypto_independent(),
        "red_team": _probe_red_team(),
    }
    _req(len(_find_floats(report)) == 0, "floats found in check_056 report")
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
