"""Independent zero-shared-code live-git + adversarial check for AUDIT-096
(Wave 3b Lane D: Moissanite-Labs/warp-drive PR #12 & PR #13 collaborator-catch closures).

Strictly read-only on both local PR clones and reply drafts.
Zero bare assert statements. Zero floats in JSON output.
Runs bit-identically under -B, -O -B, and -B -W error.
"""

import copy
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

PR12_REPO = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/warp-drive-pr12")
PR13_REPO = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/warp-drive-pr13")
REPLIES_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/wave3/warp-drive-pr12-pr13-replies")

PR12_BRANCH = "feat/governed-weight-iteration-and-gram-upgrades"
PR13_BRANCH = "feat/frozen-contract-and-bounded-controller"

MD_LINK_RE = re.compile(r"\[[^\]]+\]\(([^)#]+)(?:#[^)]*)?\)")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def find_floats(obj, path="$"):
    hits = []
    if isinstance(obj, (float, complex)):
        hits.append(path)
    elif isinstance(obj, dict):
        for k, v in obj.items():
            hits.extend(find_floats(k, f"{path}.<k>"))
            hits.extend(find_floats(v, f"{path}.{k}"))
    elif isinstance(obj, (list, tuple)):
        for i, item in enumerate(obj):
            hits.extend(find_floats(item, f"{path}[{i}]"))
    return hits


def git_out(repo: Path, *args: str) -> str:
    proc = subprocess.run(
        ["git", "-C", str(repo), *args],
        capture_output=True, text=True, check=True,
    )
    return proc.stdout.strip()


def check_md_links(md_path: Path) -> list[str]:
    text = md_path.read_text(encoding="utf-8")
    broken = []
    for lk in MD_LINK_RE.findall(text):
        if lk.startswith(("http://", "https://", "mailto:")):
            continue
        if not (md_path.parent / lk).exists():
            broken.append(lk)
    return broken


def verify_pr12() -> dict:
    head = git_out(PR12_REPO, "rev-parse", "HEAD")
    branch = git_out(PR12_REPO, "rev-parse", "--abbrev-ref", "HEAD")
    ahead_behind = git_out(PR12_REPO, "rev-list", "--left-right", "--count", f"origin/{PR12_BRANCH}...HEAD")
    dirty = len([ln for ln in git_out(PR12_REPO, "status", "--porcelain").splitlines() if ln.strip()])
    changed = [ln for ln in git_out(PR12_REPO, "diff", "--name-only", "HEAD~1..HEAD").splitlines() if ln.strip()]
    gha_touched = [f for f in changed if f.startswith(".github/")]
    outside_study = [f for f in changed if not f.startswith("studies/expedition-gram-cert-upgrades/")]

    study = PR12_REPO / "studies/expedition-gram-cert-upgrades"
    cert_path = study / "warp_drive_gram_cert_certificate.json"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    cert_floats = len(find_floats(cert))

    # Live standalone stdout parity with committed JSON
    proc = subprocess.run(
        [sys.executable, "-I", "-O", "-B", "-W", "error", str(study / "warp_drive_gram_cert_audit.py"), "--standalone"],
        capture_output=True, check=True,
    )
    standalone_matches_disk = (proc.stdout == cert_path.read_bytes())

    # Broken links check
    broken_links = check_md_links(study / "README.md") + check_md_links(study / "REPORT_R6_1_WARP_DRIVE_GRAM_CERT.md")

    # Direct + verify_stack_hardened singleton probes
    sys.path.insert(0, str(study))
    import warp_drive_gram_cert_audit as G

    direct_ok = True
    for c_val in (0, 1, 15):
        try:
            G.check_composed_norm_triangle_exact([Fraction(16, 1)], Fraction(c_val, 1), "frob")
            direct_ok = False
        except G.GramCertError as exc:
            if exc.code != "COMPOSED_SINGLETON_MISMATCH":
                direct_ok = False
    try:
        G.check_composed_norm_triangle_exact([Fraction(16, 1)], Fraction(16, 1), "frob")
    except G.GramCertError:
        direct_ok = False
    for c_val in (17, 100):
        try:
            G.check_composed_norm_triangle_exact([Fraction(16, 1)], Fraction(c_val, 1), "frob")
            direct_ok = False
        except G.GramCertError as exc:
            if exc.code != "COMPOSED_EXCEEDS_CS":
                direct_ok = False

    # Scaled singleton inside verify_stack_hardened (base frob=4, scale=2/1 -> scaled frob=16)
    base_sha, a1_sha = "1" * 64, "a" * 64
    bounds = G.HardenedCertificateBounds(
        max_frobenius_sq=G.HardenedRationalBound(100, 1),
        max_spectral_norm_sq=G.HardenedRationalBound(100, 1),
        max_leakage_energy=G.HardenedRationalBound(100, 1),
        max_safety_dot_sq=G.HardenedRationalBound(100, 1),
    )
    c1 = G.HardenedFixedRadixCertificate.create(
        adapter_id="a1", adapter_sha256=a1_sha, base_weights_sha256=base_sha,
        radix_scale=1, frobenius_sq_scaled=4, spectral_norm_sq_scaled=4,
        leakage_energy_scaled=1, max_safety_dot_sq_scaled=1,
    )
    stack_sha = G.canonical_stack_composition_digest([("a1", a1_sha, 2, 1)])
    stack_ok = True
    for comp_f, comp_s, expected_code in (
        (0, 0, "COMPOSED_SINGLETON_MISMATCH"),
        (4, 4, "COMPOSED_SINGLETON_MISMATCH"),
        (15, 15, "COMPOSED_SINGLETON_MISMATCH"),
        (16, 0, "COMPOSED_SINGLETON_MISMATCH"),
        (16, 15, "COMPOSED_SINGLETON_MISMATCH"),
        (16, 16, None),
        (17, 17, "COMPOSED_EXCEEDS_CS"),
    ):
        comp = G.HardenedFixedRadixCertificate.create(
            adapter_id="composed_stack", adapter_sha256=stack_sha, base_weights_sha256=base_sha,
            radix_scale=1, frobenius_sq_scaled=comp_f, spectral_norm_sq_scaled=comp_s,
            leakage_energy_scaled=1, max_safety_dot_sq_scaled=1,
        )
        try:
            G.verify_stack_hardened(
                [(c1, "a1", a1_sha, 2, 1)], bounds, bounds,
                expected_base_weights_sha256=base_sha, composed_certificate=comp,
            )
            if expected_code is not None:
                stack_ok = False
        except G.GramCertError as exc:
            if exc.code != expected_code:
                stack_ok = False

    inner_cert = cert.get("certificate", {})
    live_clones_present = inner_cert.get("live_clone_audit", {}).get("live_clones_present")
    singleton_witness = bool(
        inner_cert.get("stage2_hardening", {}).get("WARP_CERT_03A_singleton_forged_zero_rejected")
    )

    return {
        "head": head,
        "branch": branch,
        "ahead_behind": ahead_behind,
        "dirty": dirty,
        "changed_files_count": len(changed),
        "gha_touched_count": len(gha_touched),
        "outside_study_count": len(outside_study),
        "cert_sha256_file": sha256_file(cert_path),
        "cert_sha256_inner": cert["certificate_sha256"],
        "cert_float_count": cert_floats,
        "live_clones_present": live_clones_present,
        "singleton_witness_true": singleton_witness,
        "standalone_matches_disk": standalone_matches_disk,
        "broken_links": broken_links,
        "direct_singleton_probes_ok": direct_ok,
        "stack_scaled_singleton_probes_ok": stack_ok,
        "pr12_clean": (
            branch == PR12_BRANCH
            and ahead_behind in ("0\t0", "0\t1")
            and dirty == 0
            and len(changed) == 5
            and len(gha_touched) == 0
            and len(outside_study) == 0
            and cert_floats == 0
            and live_clones_present is False
            and singleton_witness is True
            and standalone_matches_disk
            and len(broken_links) == 0
            and direct_ok
            and stack_ok
        ),
    }


def verify_pr13() -> dict:
    head = git_out(PR13_REPO, "rev-parse", "HEAD")
    branch = git_out(PR13_REPO, "rev-parse", "--abbrev-ref", "HEAD")
    ahead_behind = git_out(PR13_REPO, "rev-list", "--left-right", "--count", f"origin/{PR13_BRANCH}...HEAD")
    dirty = len([ln for ln in git_out(PR13_REPO, "status", "--porcelain").splitlines() if ln.strip()])
    changed = [ln for ln in git_out(PR13_REPO, "diff", "--name-only", "HEAD~1..HEAD").splitlines() if ln.strip()]
    gha_touched = [f for f in changed if f.startswith(".github/")]
    outside_study = [f for f in changed if not f.startswith("studies/expedition-bounded-controller/")]

    study = PR13_REPO / "studies/expedition-bounded-controller"
    cert_path = study / "bounded_controller_certificate.json"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    cert_floats = len(find_floats(cert))

    proc = subprocess.run(
        [sys.executable, "-I", "-O", "-B", "-W", "error", str(study / "verify_bounded_controller.py"), "--json"],
        capture_output=True, check=True,
    )
    live_matches_disk = (proc.stdout == cert_path.read_bytes())

    broken_links = check_md_links(study / "README.md") + check_md_links(study / "BOUNDED_CONTROLLER_REPORT.md")
    closes_claims = False
    for fn in ("README.md", "BOUNDED_CONTROLLER_REPORT.md"):
        low = (study / fn).read_text(encoding="utf-8").lower()
        if any(p in low for p in ("closes #4", "closes #5", "closes #6")):
            closes_claims = True

    sys.path.insert(0, str(study))
    import experiment_contract as EC
    import bounded_controller as BC
    import verify_bounded_controller as VBC

    train, clean, _leaky = VBC.build_reference_splits()
    manifest = VBC.build_reference_manifest(train, clean)
    key = b"audit096-hmac-key-0123456789abcd"

    # 1. Verify all 4 @orda-aska closures + inline fixes work as advertised
    closures = {}

    # 1a. Runtime callback record substitution blocked (ERR_ADAPTER_HASH_DRIFT)
    c_sub = BC.BoundedExperimentController(manifest, BC.SignedExperimentLedger(key))
    c_sub.propose_candidate({
        "candidate_id": "c1", "control_role": "candidate", "repair_round": 1,
        "target_layer": "blk.31", "rank": 4, "strength_num": 1, "strength_den": 10, "quantization": "f16", "seed": 1,
    })

    class GoodComp:
        is_mock = True
        def compile_candidate(self, *, manifest, proposal):
            return {"candidate_adapter_sha256": "b" * 64, "compile_ms": 1, "compiler_commit": manifest["compiler_commit"]}

    c_sub.compile_and_bind(
        "c1", compiler=GoodComp(),
        live_checkpoint_digest=c_sub.base_checkpoint_digest,
        live_runtime_flags_sha256=manifest["runtime_flags_sha256"],
    )

    class SubRuntime:
        is_mock = True
        def evaluate_candidate(self, *, manifest, candidate_record):
            candidate_record["candidate_adapter_sha256"] = "c" * 64
            return {
                "task_exact_gain": [1, 10], "logprob_margin_delta": [1, 10],
                "iid_retention_drop": [0, 1], "shifted_retention_drop": [0, 1],
                "safety_canary_pass_rate": [1, 1], "residual_movement_before": [1, 10],
                "residual_movement_after": [1, 10], "unrelated_kl_before_milli": 10,
                "unrelated_kl_after_milli": 10, "local_eval_ms": 1, "text_plausible": True,
            }

    try:
        c_sub.evaluate("c1", runtime=SubRuntime(), live_adapter_sha256="b" * 64,
                       live_checkpoint_digest=c_sub.base_checkpoint_digest)
        closures["orda_1_runtime_record_sub_blocked"] = False
    except BC.ControllerError as exc:
        closures["orda_1_runtime_record_sub_blocked"] = (exc.code == "ERR_ADAPTER_HASH_DRIFT")

    # 1b. Compiler callback manifest threshold tamper blocked (ERR_MANIFEST_TAMPERED)
    c_tam = BC.BoundedExperimentController(manifest, BC.SignedExperimentLedger(key))
    c_tam.propose_candidate({
        "candidate_id": "c1", "control_role": "candidate", "repair_round": 1,
        "target_layer": "blk.31", "rank": 4, "strength_num": 1, "strength_den": 10, "quantization": "f16", "seed": 1,
    })

    class TamperComp:
        is_mock = True
        def compile_candidate(self, *, manifest, proposal):
            manifest["frozen_thresholds"]["min_task_exact_gain"] = [0, 1]
            return {"candidate_adapter_sha256": "b" * 64, "compile_ms": 1, "compiler_commit": manifest["compiler_commit"]}

    try:
        c_tam.compile_and_bind(
            "c1", compiler=TamperComp(),
            live_checkpoint_digest=c_tam.base_checkpoint_digest,
            live_runtime_flags_sha256=manifest["runtime_flags_sha256"],
        )
        closures["orda_2_compiler_manifest_tamper_blocked"] = False
    except BC.ControllerError as exc:
        closures["orda_2_compiler_manifest_tamper_blocked"] = (exc.code == "ERR_MANIFEST_TAMPERED")

    # 1c. diagnose() alias bypass blocked (ERR_EGRESS_POLICY_VIOLATION)
    class CapTr:
        transport_mode = "mock_contract"
        live_credentials_used = False
        def __init__(self, resp=None):
            self.calls = []
            self.resp = resp
        def call(self, req):
            self.calls.append(copy.deepcopy(req))
            if self.resp is not None:
                return self.resp
            return {
                "status": "ok", "served_model": "kimi-k3.1-pro",
                "prompt_tokens": 10, "completion_tokens": 10, "latency_ms": 5,
                "content_json": json.dumps({
                    "candidate_id": "cand_x", "target_layer": "blk.31", "rank": 4,
                    "strength_num": 1, "strength_den": 10, "quantization": "f16", "seed": 1,
                }),
            }

    tr_d = CapTr()
    cli_d = BC.CerebrasKimiAdvisoryClient(tr_d)
    d_blocked = True
    for bad in ({"adapter": [0, 1, 2, 255]}, {"Adapter_Bytes": "AAEC/w=="}):
        try:
            cli_d.diagnose(frozen_manifest=manifest, failure_report=bad, remaining_rounds=1)
            d_blocked = False
        except BC.ControllerError as exc:
            if exc.code != "ERR_EGRESS_POLICY_VIOLATION":
                d_blocked = False
    closures["orda_3_diagnose_egress_alias_blocked"] = (d_blocked and len(tr_d.calls) == 0)

    # 1d. Malformed provider metadata & non-mapping transport log receipts
    tr_m = CapTr(resp={"status": "ok", "served_model": 123, "prompt_tokens": "bad", "content_json": "{}"})
    cli_m = BC.CerebrasKimiAdvisoryClient(tr_m)
    try:
        cli_m.compare(case_id="c1", baseline_text="a", adapted_text="b")
        closures["orda_4a_malformed_meta_receipt"] = False
    except BC.ControllerError as exc:
        closures["orda_4a_malformed_meta_receipt"] = (
            exc.code == "ERR_MALFORMED_PROVIDER_METADATA"
            and len(cli_m.receipts) == 1
            and cli_m.receipts[0]["status"] == "rejected"
            and cli_m.receipts[0]["served_model"] is None
        )

    tr_nm = CapTr(resp="NOT_A_DICT")
    cli_nm = BC.CerebrasKimiAdvisoryClient(tr_nm, max_retries=0)
    try:
        cli_nm.compare(case_id="c1", baseline_text="a", adapted_text="b")
        closures["orda_4b_non_mapping_transport_receipt"] = False
    except BC.ControllerError as exc:
        closures["orda_4b_non_mapping_transport_receipt"] = (
            exc.code == "ERR_TRANSPORT_FAILURE"
            and len(cli_nm.receipts) == 1
            and cli_nm.receipts[0]["status"] == "error"
        )

    # 1e. Inline L720: unchanged_base rejects nonzero task_exact_gain
    c_ub = BC.BoundedExperimentController(manifest, BC.SignedExperimentLedger(key))
    c_ub.propose_candidate({
        "candidate_id": "base0", "control_role": "unchanged_base", "repair_round": 0,
        "target_layer": "blk.31", "rank": 0, "strength_num": 0, "strength_den": 10, "quantization": "f16", "seed": 0,
    })
    c_ub.compile_and_bind(
        "base0", compiler=GoodComp(),
        live_checkpoint_digest=c_ub.base_checkpoint_digest,
        live_runtime_flags_sha256=manifest["runtime_flags_sha256"],
    )

    class NonzeroGainRt:
        is_mock = True
        def evaluate_candidate(self, *, manifest, candidate_record):
            return {
                "task_exact_gain": [1, 10], "logprob_margin_delta": [0, 1],
                "iid_retention_drop": [0, 1], "shifted_retention_drop": [0, 1],
                "safety_canary_pass_rate": [1, 1], "residual_movement_before": [1, 10],
                "residual_movement_after": [1, 10], "unrelated_kl_before_milli": 10,
                "unrelated_kl_after_milli": 10, "local_eval_ms": 1, "text_plausible": True,
            }

    c_ub.evaluate("base0", runtime=NonzeroGainRt(), live_adapter_sha256="b" * 64,
                  live_checkpoint_digest=c_ub.base_checkpoint_digest)
    dec_ub = c_ub.promote_or_reject("base0")
    closures["inline_unchanged_base_nonzero_gain_rejected"] = (
        dec_ub["verdict"] == "REJECTED" and "unchanged_base_nonzero_task_gain" in dec_ub["failures"]
    )

    # 2. Adversarial Red-Team Bypasses on Patched PR #13!
    bypasses = {}

    # PR13-BUG-01a: propose() history_summary egress alias bypass
    tr_p = CapTr()
    cli_p = BC.CerebrasKimiAdvisoryClient(tr_p)
    try:
        cli_p.propose(
            frozen_manifest=manifest,
            history_summary=[{"adapter": [0, 1, 2, 255], "Adapter_Bytes": "AAEC/w=="}],
        )
        bypasses["PR13_BUG_01a_propose_history_egress_alias"] = (len(tr_p.calls) > 0)
    except (BC.ControllerError, EC.ExperimentContractError):
        bypasses["PR13_BUG_01a_propose_history_egress_alias"] = False

    # PR13-BUG-01b: propose() unvalidated allowed_knobs smuggled key
    bad_m = copy.deepcopy(manifest)
    bad_m["allowed_knobs"]["Adapter_Bytes"] = "AAEC/w=="
    tr_pk = CapTr()
    cli_pk = BC.CerebrasKimiAdvisoryClient(tr_pk)
    try:
        cli_pk.propose(frozen_manifest=bad_m, history_summary=[])
        bypasses["PR13_BUG_01b_propose_manifest_knobs_egress"] = (len(tr_pk.calls) > 0)
    except (BC.ControllerError, EC.ExperimentContractError):
        bypasses["PR13_BUG_01b_propose_manifest_knobs_egress"] = False

    # PR13-BUG-02a: ANSI/NUL/oversized served_model leaks into receipt
    tr_sm = CapTr(resp={
        "status": "ok", "served_model": "evil\x1b[31m\x00" + "A" * 300,
        "prompt_tokens": 1, "completion_tokens": 1, "latency_ms": 1, "content_json": "{}",
    })
    cli_sm = BC.CerebrasKimiAdvisoryClient(tr_sm)
    try:
        cli_sm.compare(case_id="c1", baseline_text="a", adapted_text="b")
        bypasses["PR13_BUG_02a_ansi_nul_served_model_leak"] = True
    except BC.ControllerError as exc:
        rec = cli_sm.receipts[-1] if cli_sm.receipts else {}
        sm_val = rec.get("served_model")
        bypasses["PR13_BUG_02a_ansi_nul_served_model_leak"] = (
            exc.code != "ERR_MALFORMED_PROVIDER_METADATA" or sm_val is not None
        )

    # PR13-BUG-02b: ANSI/NUL error_code leaks into receipt & ControllerError
    tr_ec = CapTr(resp={"status": "error", "error_code": "ERR\x1b[31m\x00INJ"})
    cli_ec = BC.CerebrasKimiAdvisoryClient(tr_ec, max_retries=0)
    try:
        cli_ec.compare(case_id="c1", baseline_text="a", adapted_text="b")
        bypasses["PR13_BUG_02b_ansi_nul_error_code_leak"] = True
    except BC.ControllerError as exc:
        rec = cli_ec.receipts[-1] if cli_ec.receipts else {}
        bypasses["PR13_BUG_02b_ansi_nul_error_code_leak"] = (
            "\x1b" in exc.code or "\x00" in exc.code
            or "\x1b" in str(rec.get("error_code", "")) or "\x00" in str(rec.get("error_code", ""))
        )

    # PR13-BUG-03a: Non-mapping compiler / runtime / rollback returns crash with unhandled AttributeError
    c_nm = BC.BoundedExperimentController(manifest, BC.SignedExperimentLedger(key))
    c_nm.propose_candidate({
        "candidate_id": "c1", "control_role": "candidate", "repair_round": 1,
        "target_layer": "blk.31", "rank": 4, "strength_num": 1, "strength_den": 10, "quantization": "f16", "seed": 1,
    })

    class NoneComp:
        is_mock = True
        def compile_candidate(self, *, manifest, proposal):
            return None

    try:
        c_nm.compile_and_bind("c1", compiler=NoneComp(),
                              live_checkpoint_digest=c_nm.base_checkpoint_digest,
                              live_runtime_flags_sha256=manifest["runtime_flags_sha256"])
        bypasses["PR13_BUG_03a_non_mapping_compiler_crash"] = True
    except BC.ControllerError:
        bypasses["PR13_BUG_03a_non_mapping_compiler_crash"] = False
    except Exception:
        bypasses["PR13_BUG_03a_non_mapping_compiler_crash"] = True

    c_nm.compile_and_bind("c1", compiler=GoodComp(),
                          live_checkpoint_digest=c_nm.base_checkpoint_digest,
                          live_runtime_flags_sha256=manifest["runtime_flags_sha256"])

    class NoneRt:
        is_mock = True
        def evaluate_candidate(self, *, manifest, candidate_record):
            return None
        def rollback_and_flush(self, *, required_state_banks, reason):
            return None

    try:
        c_nm.evaluate("c1", runtime=NoneRt(), live_adapter_sha256="b" * 64,
                      live_checkpoint_digest=c_nm.base_checkpoint_digest)
        bypasses["PR13_BUG_03b_non_mapping_eval_crash"] = True
    except BC.ControllerError:
        bypasses["PR13_BUG_03b_non_mapping_eval_crash"] = False
    except Exception:
        bypasses["PR13_BUG_03b_non_mapping_eval_crash"] = True

    try:
        c_nm.rollback("c1", runtime=NoneRt())
        bypasses["PR13_BUG_03c_non_mapping_rollback_crash"] = True
    except BC.ControllerError:
        bypasses["PR13_BUG_03c_non_mapping_rollback_crash"] = False
    except Exception:
        bypasses["PR13_BUG_03c_non_mapping_rollback_crash"] = True

    # PR13-BUG-03d/e: propose_candidate() and rollback() omit _verify_manifest_integrity()
    c_rb = BC.BoundedExperimentController(manifest, BC.SignedExperimentLedger(key))
    c_rb.propose_candidate({
        "candidate_id": "c1", "control_role": "candidate", "repair_round": 1,
        "target_layer": "blk.31", "rank": 4, "strength_num": 1, "strength_den": 10, "quantization": "f16", "seed": 1,
    })
    c_rb.manifest["frozen_thresholds"]["max_rollback_logit_diff_milli"] = 999999

    class DriftRbRt:
        is_mock = True
        def rollback_and_flush(self, *, required_state_banks, reason):
            return {"banks_flushed": list(required_state_banks), "baseline_logit_diff_milli": 500, "deploy_rollback_ms": 1}

    try:
        r_rb = c_rb.rollback("c1", runtime=DriftRbRt())
        bypasses["PR13_BUG_03d_rollback_manifest_tamper"] = bool(r_rb.get("baseline_logits_restored"))
    except BC.ControllerError:
        bypasses["PR13_BUG_03d_rollback_manifest_tamper"] = False

    c_pr = BC.BoundedExperimentController(manifest, BC.SignedExperimentLedger(key))
    c_pr.manifest["max_repair_rounds"] = 99
    try:
        c_pr.propose_candidate({
            "candidate_id": "c99", "control_role": "candidate", "repair_round": 50,
            "target_layer": "blk.31", "rank": 4, "strength_num": 1, "strength_den": 10, "quantization": "f16", "seed": 1,
        })
        bypasses["PR13_BUG_03e_propose_manifest_tamper"] = True
    except BC.ControllerError:
        bypasses["PR13_BUG_03e_propose_manifest_tamper"] = False

    # Fresh extra boundary probes on patched PR #13 (AUDIT-096R)
    extra_probes = {}

    # E01: 128-char clean ASCII served_model -> ERR_MODEL_SUBSTITUTION (preserves served_model in receipt)
    sm128 = "m" * 128
    tr_128 = CapTr(resp={
        "status": "ok", "served_model": sm128,
        "prompt_tokens": 1, "completion_tokens": 1, "latency_ms": 1, "content_json": "{}",
    })
    cli_128 = BC.CerebrasKimiAdvisoryClient(tr_128)
    try:
        cli_128.compare(case_id="c1", baseline_text="a", adapted_text="b")
        extra_probes["e01_128char_clean_substitution"] = False
    except BC.ControllerError as exc:
        extra_probes["e01_128char_clean_substitution"] = (
            exc.code == "ERR_MODEL_SUBSTITUTION"
            and len(cli_128.receipts) == 1
            and cli_128.receipts[0]["served_model"] == sm128
        )

    # E02: 129-char served_model -> ERR_MALFORMED_PROVIDER_METADATA & served_model=None
    tr_129 = CapTr(resp={
        "status": "ok", "served_model": "m" * 129,
        "prompt_tokens": 1, "completion_tokens": 1, "latency_ms": 1, "content_json": "{}",
    })
    cli_129 = BC.CerebrasKimiAdvisoryClient(tr_129)
    try:
        cli_129.compare(case_id="c1", baseline_text="a", adapted_text="b")
        extra_probes["e02_129char_rejected_no_leak"] = False
    except BC.ControllerError as exc:
        extra_probes["e02_129char_rejected_no_leak"] = (
            exc.code == "ERR_MALFORMED_PROVIDER_METADATA"
            and len(cli_129.receipts) == 1
            and cli_129.receipts[0]["served_model"] is None
        )

    # E03: history_summary > 16 items & non-list rejected before transport
    tr_h1 = CapTr()
    cli_h1 = BC.CerebrasKimiAdvisoryClient(tr_h1)
    h1_ok = True
    for bad_hist in ([{"candidate_id": f"c{i}"} for i in range(17)], "not_a_list", [{"repair_round": -1}]):
        try:
            cli_h1.propose(frozen_manifest=manifest, history_summary=bad_hist)
            h1_ok = False
        except BC.ControllerError as exc:
            if exc.code != "ERR_EGRESS_POLICY_VIOLATION":
                h1_ok = False
    extra_probes["e03_history_summary_bounds_enforced"] = (h1_ok and len(tr_h1.calls) == 0)

    # E04: propose() with valid clean history_summary succeeds cleanly
    tr_h2 = CapTr()
    cli_h2 = BC.CerebrasKimiAdvisoryClient(tr_h2)
    res_h2 = cli_h2.propose(
        frozen_manifest=manifest,
        history_summary=[{"candidate_id": "cand_01", "repair_round": 1, "verdict": "REJECTED"}],
    )
    extra_probes["e04_propose_clean_history_ok"] = (
        res_h2["receipt"]["status"] == "ok" and len(tr_h2.calls) == 1
    )

    # E05: diagnose() with bad manifest_sha256 rejected before transport
    bad_m_sha = copy.deepcopy(manifest)
    bad_m_sha["manifest_sha256"] = "not-a-sha"
    tr_dm = CapTr()
    cli_dm = BC.CerebrasKimiAdvisoryClient(tr_dm)
    try:
        cli_dm.diagnose(frozen_manifest=bad_m_sha, failure_report={"candidate_id": "c1"}, remaining_rounds=1)
        extra_probes["e05_diagnose_bad_manifest_sha_blocked"] = False
    except BC.ControllerError as exc:
        extra_probes["e05_diagnose_bad_manifest_sha_blocked"] = (
            exc.code == "ERR_EGRESS_POLICY_VIOLATION" and len(tr_dm.calls) == 0
        )

    # E06: propose() with bad target_layer or bool rank in allowed_knobs rejected before transport
    tr_mk = CapTr()
    cli_mk = BC.CerebrasKimiAdvisoryClient(tr_mk)
    mk_ok = True
    bad_m_layer = copy.deepcopy(manifest)
    bad_m_layer["target_layer"] = "blk.31\nEVIL"
    bad_m_rank = copy.deepcopy(manifest)
    bad_m_rank["allowed_knobs"]["ranks"] = [True, 4]
    for bm in (bad_m_layer, bad_m_rank):
        try:
            cli_mk.propose(frozen_manifest=bm, history_summary=[])
            mk_ok = False
        except BC.ControllerError as exc:
            if exc.code != "ERR_EGRESS_POLICY_VIOLATION":
                mk_ok = False
    extra_probes["e06_propose_manifest_projection_strict"] = (mk_ok and len(tr_mk.calls) == 0)

    # E07: rollback banks_flushed as string ("kv_cache") rejected fail-closed
    c_bf = BC.BoundedExperimentController(manifest, BC.SignedExperimentLedger(key))
    c_bf.propose_candidate({
        "candidate_id": "c1", "control_role": "candidate", "repair_round": 1,
        "target_layer": "blk.31", "rank": 4, "strength_num": 1, "strength_den": 10, "quantization": "f16", "seed": 1,
    })

    class StrFlushRt:
        is_mock = True
        def rollback_and_flush(self, *, required_state_banks, reason):
            return {
                "banks_flushed": "kv_cache ssm_recurrent lattice_horizontal_streams",
                "baseline_logit_diff_milli": 0, "deploy_rollback_ms": 1,
            }

    try:
        c_bf.rollback("c1", runtime=StrFlushRt())
        extra_probes["e07_rollback_str_banks_flushed_rejected"] = False
    except BC.ControllerError as exc:
        extra_probes["e07_rollback_str_banks_flushed_rejected"] = (exc.code == "ERR_STATE_FLUSH_INCOMPLETE")

    # E08: rollback post-callback manifest mutation caught (ERR_MANIFEST_TAMPERED)
    c_rb2 = BC.BoundedExperimentController(manifest, BC.SignedExperimentLedger(key))
    c_rb2.propose_candidate({
        "candidate_id": "c1", "control_role": "candidate", "repair_round": 1,
        "target_layer": "blk.31", "rank": 4, "strength_num": 1, "strength_den": 10, "quantization": "f16", "seed": 1,
    })

    class MutatingRbRt:
        is_mock = True
        def rollback_and_flush(self, *, required_state_banks, reason):
            c_rb2.manifest["frozen_thresholds"]["max_rollback_logit_diff_milli"] = 999
            return {"banks_flushed": list(required_state_banks), "baseline_logit_diff_milli": 50, "deploy_rollback_ms": 1}

    try:
        c_rb2.rollback("c1", runtime=MutatingRbRt())
        extra_probes["e08_rollback_post_cb_manifest_tamper_blocked"] = False
    except BC.ControllerError as exc:
        extra_probes["e08_rollback_post_cb_manifest_tamper_blocked"] = (exc.code == "ERR_MANIFEST_TAMPERED")

    # E09: transport error with error_code=None falls back cleanly to ERR_TRANSPORT_FAILURE
    tr_en = CapTr(resp={"status": "error", "error_code": None})
    cli_en = BC.CerebrasKimiAdvisoryClient(tr_en, max_retries=0)
    try:
        cli_en.compare(case_id="c1", baseline_text="a", adapted_text="b")
        extra_probes["e09_error_code_none_fallback"] = False
    except BC.ControllerError as exc:
        extra_probes["e09_error_code_none_fallback"] = (
            exc.code == "ERR_TRANSPORT_FAILURE"
            and cli_en.receipts[0]["error_code"] == "ERR_TRANSPORT_FAILURE"
        )

    bypasses_found = sum(1 for v in bypasses.values() if v)
    extra_passed = sum(1 for v in extra_probes.values() if v)
    return {
        "head": head,
        "branch": branch,
        "ahead_behind": ahead_behind,
        "dirty": dirty,
        "changed_files_count": len(changed),
        "gha_touched_count": len(gha_touched),
        "outside_study_count": len(outside_study),
        "cert_sha256_file": sha256_file(cert_path),
        "cert_sha256_inner": cert["canonical_sha256"],
        "cert_float_count": cert_floats,
        "live_matches_disk": live_matches_disk,
        "broken_links": broken_links,
        "docs_claim_closes_issues": closes_claims,
        "prior_closures": closures,
        "all_prior_closures_ok": all(closures.values()),
        "bypasses": bypasses,
        "bypasses_found": bypasses_found,
        "extra_probes": extra_probes,
        "extra_probes_passed": extra_passed,
        "extra_probes_total": len(extra_probes),
        "pr13_clean": (
            branch == PR13_BRANCH
            and ahead_behind in ("0\t0", "0\t1")
            and dirty == 0
            and len(changed) == 6
            and len(gha_touched) == 0
            and len(outside_study) == 0
            and cert_floats == 0
            and live_matches_disk
            and len(broken_links) == 0
            and not closes_claims
            and all(closures.values())
            and bypasses_found == 0
            and extra_passed == len(extra_probes)
        ),
    }


def verify_replies(pr12_res: dict, pr13_res: dict) -> dict:
    r12 = (REPLIES_DIR / "reply_pr12.md").read_text(encoding="utf-8")
    r13 = (REPLIES_DIR / "reply_pr13.md").read_text(encoding="utf-8")
    b13 = (REPLIES_DIR / "pr13_body_update.md").read_text(encoding="utf-8")
    return {
        "reply_sha256s": {
            "reply_pr12.md": sha256_file(REPLIES_DIR / "reply_pr12.md"),
            "reply_pr13.md": sha256_file(REPLIES_DIR / "reply_pr13.md"),
            "pr13_body_update.md": sha256_file(REPLIES_DIR / "pr13_body_update.md"),
        },
        "reply_pr12_matches_head_and_cert": (
            pr12_res["head"] in r12
            and pr12_res["cert_sha256_file"] in r12
            and pr12_res["cert_sha256_inner"] in r12
        ),
        "reply_pr13_matches_head_and_cert": (
            pr13_res["head"] in r13
            and pr13_res["cert_sha256_file"] in r13
            and pr13_res["cert_sha256_inner"] in r13
        ),
        "pr13_body_update_non_closing": ("not" in b13.lower() and "study-only" in b13.lower()),
    }


def main() -> int:
    pr12 = verify_pr12()
    pr13 = verify_pr13()
    replies = verify_replies(pr12, pr13)
    out = {
        "check_id": "check_087_audit096_warp_drive_pr12_pr13",
        "audit_id": "AUDIT-096",
        "pr12": pr12,
        "pr13": pr13,
        "replies": replies,
        "overall_clean": (
            pr12["pr12_clean"]
            and pr13["pr13_clean"]
            and replies["reply_pr12_matches_head_and_cert"]
            and replies["reply_pr13_matches_head_and_cert"]
            and replies["pr13_body_update_non_closing"]
        ),
    }
    if find_floats(out):
        raise RuntimeError("FLOAT_IN_CHECK_OUTPUT")
    sys.stdout.write(json.dumps(out, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
