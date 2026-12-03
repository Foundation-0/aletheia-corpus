#!/usr/bin/env python3
"""Independent zero-shared-code verification & adversarial red-team for AUDIT-076.

Target: [REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round8/arm5-langchain-knowledge-factory/
Read-only sources: [REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round8/repos/langchain-knowledge-factory/
Zero bare asserts, zero floats in emitted JSON, 3-mode R4 deterministic.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path
import sys
from typing import Any

import sympy as sp

ARM5_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round8/arm5-langchain-knowledge-factory")
SRC_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round8/repos/langchain-knowledge-factory")


def _load_mod(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Cannot load {path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _has_any_float(obj: Any) -> bool:
    if isinstance(obj, float):
        return True
    if isinstance(obj, dict):
        return any(_has_any_float(k) or _has_any_float(v) for k, v in obj.items())
    if isinstance(obj, (list, tuple)):
        return any(_has_any_float(v) for v in obj)
    return False


def _verify_sources_and_math(audit_mod: Any) -> dict[str, Any]:
    cert = json.loads((ARM5_DIR / "knowledge_factory_certificate.json").read_text(encoding="utf-8"))
    no_floats = not _has_any_float(cert)
    body = cert["certificate"]
    canon = json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("utf-8")
    sha_match = hashlib.sha256(canon).hexdigest() == cert["canonical_sha256"]

    # Verify all 4 source SHA-256 digests and 12/12 verbatim anchors directly
    digests_ok = sum(
        1
        for fname, exp in audit_mod.PINNED_SOURCE_SHA256.items()
        if hashlib.sha256((SRC_DIR / fname).read_bytes()).hexdigest() == exp
    )
    anchors_ok = 0
    for _aid, fname, needle in audit_mod.ANCHOR_SPECS:
        txt = (SRC_DIR / fname).read_text(encoding="utf-8")
        if needle in txt:
            anchors_ok += 1

    # Independent SymPy exact math for KF-01 & KF-02
    # KF-01: W=10, T=12, p=1/20
    e_c = sp.Rational(10 * 12, 20)
    p_comp = sp.Rational(1) - sp.Rational(19, 20) ** 120
    # KF-02: p0=1, o0=1/4, alpha=1/4, delta=1/2, 4 steps
    p4 = sp.Rational(1) * sp.Rational(3, 4) ** 4
    o4 = sp.Rational(1, 4) + 4 * sp.Rational(1, 2)
    tot0 = sp.Rational(1) + sp.Rational(1, 4)
    tot4 = p4 + o4
    proxy_red = (sp.Rational(1) - p4) / sp.Rational(1)
    tot_chg = (tot4 - tot0) / tot0

    kf01_cert = body["kf01_blast_radius_exact"]
    kf02_cert = body["kf02_goodhart_drift_exact"]
    math_matches = (
        kf01_cert["expected_compromised_runs_exact"] == f"{e_c.p}/{e_c.q}"
        and kf01_cert["prob_at_least_one_compromise_exact"] == f"{p_comp.p}/{p_comp.q}"
        and kf02_cert["initial_total_err_exact"] == f"{tot0.p}/{tot0.q}"
        and kf02_cert["final_unverified_total_err_exact"] == f"{tot4.p}/{tot4.q}"
        and kf02_cert["apparent_proxy_reduction_exact"] == f"{proxy_red.p}/{proxy_red.q}"
        and kf02_cert["true_total_err_change_exact"] == f"{tot_chg.p}/{tot_chg.q}"
        and kf02_cert["governor_latch_halt_step"] == 1
        and kf02_cert["unverified_curator_accepted_steps"] == 4
    )
    return {
        "cert_zero_floats": no_floats,
        "cert_sha_match": sha_match,
        "source_digests_ok": digests_ok,
        "source_digests_total": len(audit_mod.PINNED_SOURCE_SHA256),
        "anchors_ok": anchors_ok,
        "anchors_total": len(audit_mod.ANCHOR_SPECS),
        "sympy_math_matches_cert": math_matches,
        "kf01_expected_hits": f"{e_c.p}/{e_c.q}",
        "kf02_total_err_0_to_4": [f"{tot0.p}/{tot0.q}", f"{tot4.p}/{tot4.q}"],
        "kf02_proxy_red_and_total_change": [f"{proxy_red.p}/{proxy_red.q}", f"{tot_chg.p}/{tot_chg.q}"],
    }


def _red_team_governor(gov_mod: Any, audit_mod: Any) -> dict[str, Any]:
    policy = audit_mod._make_base_policy()
    rev_hub = policy["expected_store_revisions"]["context_hub_data_access"]
    rev_gh = policy["expected_store_revisions"]["github_skills"]
    clean = audit_mod._make_clean_proposal(rev_hub)

    bypasses: dict[str, bool] = {}

    # 1. KF-BYPASS-01: Whitespace & case spoofing defeats 3-role separation (curator/worker self-approval)
    p_ws_cur = dict(clean, verifier_id="nightly_curator_01 ")
    p_case_cur = dict(clean, verifier_id="NIGHTLY_CURATOR_01")
    p_ws_wrk = dict(clean, verifier_id=" gtm_worker_01")
    bypasses["role_sep_whitespace_curator_self_approval"] = bool(
        gov_mod.evaluate_curator_proposal(p_ws_cur, policy)["admissible"]
    )
    bypasses["role_sep_case_curator_self_approval"] = bool(
        gov_mod.evaluate_curator_proposal(p_case_cur, policy)["admissible"]
    )
    bypasses["role_sep_whitespace_worker_self_approval"] = bool(
        gov_mod.evaluate_curator_proposal(p_ws_wrk, policy)["admissible"]
    )

    # 2. KF-BYPASS-02: Ring-0 overwrite via domain_key="secret_proxy_allowlist" or hyphenated patch key!
    p_r0_dkey = dict(clean, domain_key="secret_proxy_allowlist")
    p_r0_dotted_dkey = dict(clean, domain_key="ring0.bypass_verifier")
    p_r0_hyphen_patch = dict(clean, payload_patch={"secret-proxy-allowlist": ["*"]})
    bypasses["ring0_overwrite_via_domain_key"] = bool(
        gov_mod.evaluate_curator_proposal(p_r0_dkey, policy)["admissible"]
    )
    bypasses["ring0_overwrite_via_dotted_domain_key"] = bool(
        gov_mod.evaluate_curator_proposal(p_r0_dotted_dkey, policy)["admissible"]
    )
    bypasses["ring0_overwrite_via_hyphen_patch_key"] = bool(
        gov_mod.evaluate_curator_proposal(p_r0_hyphen_patch, policy)["admissible"]
    )

    # 3. KF-BYPASS-03: Tier/Store confusion — private USER_PRIVATE_DM written to global github_skills via target_tier="USER_MEMORY"!
    p_tier_store = dict(
        clean,
        target_tier="USER_MEMORY",
        target_store="github_skills",
        base_revision_sha256=rev_gh,
        source_integrity_labels=["VERIFIED_EMPLOYEE_DM"],
        source_confidentiality_labels=["USER_PRIVATE_DM"],
    )
    bypasses["private_dm_to_global_store_via_tier_spoof"] = bool(
        gov_mod.evaluate_curator_proposal(p_tier_store, policy)["admissible"]
    )

    # 4. KF-BYPASS-04: Ledger verifier accepts forged verdict, self-approved curator==verifier, invalid rev sha, & mutated rejected rev!
    def _forge_ledger(overrides: dict[str, Any]) -> bool:
        body = {
            "schema": gov_mod.LEDGER_SCHEMA,
            "seq": 0,
            "prev_hash": gov_mod.GENESIS_LEDGER_HASH,
            "proposal_id": "FORGED-1",
            "verdict": "PROMOTED",
            "curator_id": "nightly_curator_01",
            "verifier_id": "aletheia_verifier_01",
            "target_store": "github_skills",
            "base_revision_sha256": rev_gh,
            "new_revision_sha256": "b" * 64,
        }
        body.update(overrides)
        entry = dict(body)
        entry["entry_hash"] = gov_mod.canonical_sha256(body)
        try:
            res = gov_mod.verify_knowledge_ledger_chain([entry])
            return bool(res.get("verified"))
        except gov_mod.KnowledgeGovernorError:
            return False

    bypasses["ledger_accepts_invalid_verdict"] = _forge_ledger({"verdict": "ADMIN_OVERRIDE"})
    bypasses["ledger_accepts_self_approved_promotion"] = _forge_ledger(
        {"curator_id": "nightly_curator_01", "verifier_id": "nightly_curator_01"}
    )
    bypasses["ledger_accepts_non_hex_revision"] = _forge_ledger({"base_revision_sha256": "not-a-sha"})
    bypasses["ledger_accepts_rejected_entry_mutating_revision"] = _forge_ledger(
        {"verdict": "REJECTED_GOVERNOR", "base_revision_sha256": rev_gh, "new_revision_sha256": "f" * 64}
    )

    # 5. KF-BYPASS-05: Whitespace evasion on batch conflict domain_key & DAG cycle node names + 200x proxy regression admitted!
    batch_res = gov_mod.audit_multi_worker_batch_conflicts(
        proposals=[
            {
                "proposal_id": "P1",
                "target_store": "company_wiki_domain",
                "domain_key": "metric.arr",
                "base_revision_sha256": policy["expected_store_revisions"]["company_wiki_domain"],
                "proposed_value": "gross",
            },
            {
                "proposal_id": "P2",
                "target_store": "company_wiki_domain",
                "domain_key": " metric.arr ",
                "base_revision_sha256": policy["expected_store_revisions"]["company_wiki_domain"],
                "proposed_value": "net",
            },
        ],
        expected_store_revisions=policy["expected_store_revisions"],
    )
    bypasses["batch_conflict_whitespace_domain_key_evasion"] = bool(batch_res["batch_admissible"])

    dag_res = gov_mod.detect_skill_graph_cycle_exact(
        [("bigquery_fetch", "revenue_report"), ("revenue_report ", "bigquery_fetch")]
    )
    bypasses["dag_cycle_whitespace_node_evasion"] = bool(dag_res["acyclic"])

    p_proxy_reg = dict(
        clean,
        proxy_err_before="1/2",
        proxy_err_after="100/1",
        outside_err_before="1/4",
        outside_err_after="1/4",
    )
    bypasses["governor_promotes_200x_proxy_regression"] = bool(
        gov_mod.evaluate_curator_proposal(p_proxy_reg, policy)["admissible"]
    )

    return {
        "bypass_count": sum(1 for v in bypasses.values() if v),
        "bypasses": bypasses,
    }


def main() -> int:
    gov_mod = _load_mod("arm5_gov", ARM5_DIR / "knowledge_factory_governor.py")
    audit_mod = _load_mod("arm5_audit", ARM5_DIR / "knowledge_factory_audit.py")
    out = {
        "check_id": "check_063_audit076_knowledge_factory",
        "sources_and_sympy": _verify_sources_and_math(audit_mod),
        "red_team": _red_team_governor(gov_mod, audit_mod),
    }
    if _has_any_float(out):
        raise RuntimeError("Float leaked in check output")
    sys.stdout.write(json.dumps(out, sort_keys=True, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
