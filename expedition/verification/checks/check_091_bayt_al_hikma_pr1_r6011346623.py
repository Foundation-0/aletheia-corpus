#!/usr/bin/env python3
"""Independent zero-float clean-room verifier for AUDIT-096R (Foundation-0/bayt-al-hikma#1).

Verifies closure of ALL 9/9 items of @orda-aska Review 6011346623 against local commit
15d48261df82fe010a9731c6cc174001c34f9284 + staged reply & PR body draft.

Pure Python 3 stdlib, zero floats, zero bare assert statements, strictly read-only on repo.
"""

from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import Any

REPO = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/bayt-al-hikma")
DRAFT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/wave3/bayt-al-hikma-review-closure/REPLY_AND_PR1_BODY_6011346623.md")
CORP = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/wave3/repos/arabic")
EXPECTED_HEAD = "15d48261df82fe010a9731c6cc174001c34f9284"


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
    checks: dict[str, bool] = {}

    # 1. Git state, cleanliness, zero pycache, draft hygiene
    head = subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "HEAD"], text=True).strip()
    branch = subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "--abbrev-ref", "HEAD"], text=True).strip()
    dirty = subprocess.check_output(["git", "-C", str(REPO), "status", "--porcelain"], text=True).strip()
    ab = subprocess.check_output(
        ["git", "-C", str(REPO), "rev-list", "--left-right", "--count", "origin/feat/initial-bayt-al-hikma-studies...HEAD"],
        text=True,
    ).strip()
    pycache_cnt = sum(1 for _ in REPO.rglob("__pycache__"))
    checks["git_head_exact"] = head == EXPECTED_HEAD
    checks["git_branch_exact"] = branch == "feat/initial-bayt-al-hikma-studies"
    checks["git_ahead_1_or_pushed"] = ab in ("0\t1", "0\t0")
    checks["git_dirty_zero"] = dirty == ""
    checks["pycache_zero"] = pycache_cnt == 0

    draft_txt = DRAFT.read_text(encoding="utf-8")
    checks["draft_no_leaks_and_mentions_head"] = (
        ("/home/" not in draft_txt)
        and ("file:///" not in draft_txt)
        and (EXPECTED_HEAD[:8] in draft_txt)
    )

    # 2. Item 1: fetch_corpora.py manifest (9 corpora, URLs, licences, SHA-256) & --verify-only
    mf_r = subprocess.run(
        [sys.executable, "-I", "-B", "-W", "error", str(REPO / "fetch_corpora.py"), "--manifest-json"],
        capture_output=True,
        text=True,
        check=False,
    )
    mf_obj = json.loads(mf_r.stdout) if mf_r.returncode == 0 else {}
    checks["r1_fetch_manifest_9_corpora_zero_float"] = (
        mf_r.returncode == 0
        and mf_obj.get("count") == 9
        and not _has_float(mf_obj)
        and all(
            isinstance(e.get("url"), str) and e["url"].startswith("https://")
            and isinstance(e.get("license"), str) and len(e["license"]) > 0
            and isinstance(e.get("sha256"), str) and len(e["sha256"]) == 64
            for e in mf_obj.get("files", [])
        )
    )
    vo_r = subprocess.run(
        [sys.executable, "-I", "-B", "-W", "error", str(REPO / "fetch_corpora.py"), "--verify-only", "--dest", str(CORP)],
        capture_output=True,
        text=True,
        check=False,
    )
    vo_obj = json.loads(vo_r.stdout) if vo_r.returncode == 0 else {}
    checks["r1_fetch_verify_only_9_of_9"] = (
        vo_r.returncode == 0
        and vo_obj.get("count") == 9
        and all(e.get("status") == "verified_existing" for e in vo_obj.get("files", []))
    )

    # 3. Item 1 & 7: verify_all_standalone.py offline --json (from /tmp) & tamper rejection
    off_r = subprocess.run(
        [sys.executable, "-I", "-B", "-W", "error", str(REPO / "verify_all_standalone.py"), "--json"],
        cwd="/tmp",
        capture_output=True,
        text=True,
        check=False,
    )
    off_obj = json.loads(off_r.stdout) if off_r.returncode == 0 else {}
    checks["r1_offline_verifier_honest_flags"] = (
        off_r.returncode == 0
        and off_obj.get("passed") is True
        and off_obj.get("execution_mode") == "offline_standalone_and_fixture_replay"
        and off_obj.get("arabic_live_corpora_recounted") is False
        and off_obj.get("studies_passed") == 4
        and off_obj.get("total_files_verified") == 20
        and not _has_float(off_obj)
    )

    # 4. Items 2, 3, 4, 5: Verify committed live certificates & PREREGISTERED_HYPOTHESES.md
    prereg_txt = (REPO / "PREREGISTERED_HYPOTHESES.md").read_text(encoding="utf-8")
    checks["r2_prereg_b250_synced_and_no_b200"] = (
        "B = 250" in prereg_txt
        and "12/251" in prereg_txt
        and "42/251" in prereg_txt
        and "split_half_internal_consistency" in prereg_txt
        and "1/201" not in prereg_txt
    )

    cont_cert = json.loads((REPO / "arabic-continuum/arabic_continuum_certificate.json").read_text(encoding="utf-8"))
    lex_cert = json.loads((REPO / "arabic-lexicon/arabic_lexicon_certificate.json").read_text(encoding="utf-8"))
    poly_cert = json.loads((REPO / "polymath-lineage/bayt_al_hikma_polymath_certificate.json").read_text(encoding="utf-8"))
    veins_cert = json.loads((REPO / "veins-and-branches/bayt_al_hikma_veins_certificate.json").read_text(encoding="utf-8"))

    checks["all_4_certs_zero_float"] = not any(_has_float(c) for c in (cont_cert, lex_cert, poly_cert, veins_cert))
    checks["r2_r3_r4_continuum_cert_honest"] = (
        cont_cert.get("mode") == "live_corpus_recount"
        and cont_cert.get("live_corpus_recounted") is True
        and cont_cert.get("feature_naming_guard", {}).get("guard_scope") == "feature_label_filter_only_not_statistical_proof"
        and cont_cert.get("cohesion_lift_reverses_absolute_ladder") is True
        and cont_cert.get("boundary_inclusio_status") == "EXPLORATORY_INCONCLUSIVE_NOT_SEPARATED"
        and cont_cert.get("pillar1_root_pattern_lattice", {}).get("n_shuffles") == 250
        and cont_cert.get("pillar2_ring_vs_inclusio_multishuffle", {}).get("pointwise_mirror_falsified") is True
    )
    checks["r5_lexicon_cert_honest"] = (
        lex_cert.get("mode") == "live_corpus_recount"
        and lex_cert.get("live_corpus_recounted") is True
        and lex_cert.get("within_root_wazn_claim_scope") == "single_corpus_descriptive_morphology"
        and lex_cert.get("form_tagged_openiti_control_present") is False
        and lex_cert.get("pillar2_context_neighborhood_topology", {}).get("split_half_label") == "split_half_internal_consistency_not_unseen"
        and lex_cert.get("pillar3_two_layer_projection_defect", {}).get("all_distance_strata_positive_both") is True
        and lex_cert.get("pillar3_two_layer_projection_defect", {}).get("lemma_shuffle_significant_both") is True
    )

    # 5. Items 6, 8, 9: Lineage active-voice impossibility rejection, citations, zero vault digests, N0, minor fixes
    sys.path.insert(0, str(REPO / "polymath-lineage"))
    sys.path.insert(0, str(REPO / "veins-and-branches"))
    import bayt_al_hikma_polymath_certifier as pc
    import bayt_al_hikma_veins_certifier as vc

    # Exact @orda-aska probe: source died 850, target born 1201, relation='critiqued' MUST FAIL in BOTH
    p_nodes = list(copy.deepcopy(pc.BAYT_AL_HIKMA_NODES))
    p_edges = list(copy.deepcopy(pc.BAYT_AL_HIKMA_EDGES))
    p_edges.append({
        "source": "khwarizmi",  # died 850
        "target": "tusi",       # born 1201
        "relation": "critiqued",
        "citation": {"work": "probe", "edition": "probe", "location": "p. 1"},
    })
    poly_850_rejected = False
    try:
        res_p = pc.certify_polymath_lineage_graph(p_nodes, p_edges)
        poly_850_rejected = (res_p.get("certified") is False)
    except ValueError:
        poly_850_rejected = True

    v_nodes = list(copy.deepcopy(vc.EXTENDED_POLYMATH_NODES))
    v_edges = list(copy.deepcopy(vc.EXTENDED_POLYMATH_EDGES))
    v_edges.append({
        "source": "khwarizmi",  # died 850
        "target": "tusi",       # born 1201
        "relation": "critiqued",
        "citation": {"work": "probe", "edition": "probe", "location": "p. 1"},
    })
    veins_850_rejected = False
    try:
        res_v = vc.certify_extended_polymath_dag(v_nodes, v_edges)
        veins_850_rejected = (res_v.get("certified") is False)
    except ValueError:
        veins_850_rejected = True

    p_biruni = poly_cert.get("pillar4_kindi_biruni_tusi_jazari", {}).get("biruni_nandana_geodesy_analysis", {})
    p_lin = poly_cert.get("pillar5_lineage_and_certifiers", {}).get("lineage_graph_receipt", {})
    v_brah = veins_cert.get("pillar1_tributary_veins", {}).get("brahmagupta_bhavana_and_chakravala", {})
    v_grk = veins_cert.get("pillar1_tributary_veins", {}).get("greek_syriac_baghdad_veins", {})
    v_kashi = veins_cert.get("pillar3_kashi_banach_and_pi", {}).get("kashi_3_times_2_28_gon_pi", {})
    v_lin = veins_cert.get("pillar5_lineage_and_certifiers", {}).get("extended_lineage_dag_receipt", {})

    checks["r6_both_lineage_reject_850_critiqued_1201"] = poly_850_rejected and veins_850_rejected
    checks["r6_r8_r9_polymath_cert_clean"] = (
        poly_cert.get("novelty_classification", {}).get("honest_tier") == "N0"
        and p_lin.get("encoding_consistency_only") is True
        and p_lin.get("all_nodes_and_edges_cited") is True
        and not hasattr(pc, "PINNED_VAULT_DIGESTS")
        and p_biruni.get("epistemic_status") == "ARITHMETIC_FIT_HYPOTHESIS_SINGLE_NUMBER"
        and len(p_biruni.get("sexagesimal_truncation_sensitivity", {})) == 4
    )
    checks["r6_r8_r9_veins_cert_clean"] = (
        veins_cert.get("novelty_classification", {}).get("honest_tier") == "N0"
        and v_lin.get("encoding_consistency_only") is True
        and v_lin.get("all_nodes_and_edges_cited") is True
        and not hasattr(vc, "PINNED_VAULT_DIGESTS")
        and v_brah.get("chakravala_D61_steps") == 13
        and v_grk.get("archimedes_96gon_bracket_dec6_conservative") == ["3.141031", "3.142715"]
        and "2.481" in str(v_kashi.get("base60_10place_conservative_pi_width_e17_ceil", ""))
        and "2.398" in str(v_kashi.get("base60_10place_floored_pi_width_e17", ""))
    )

    # 6. Markdown links & README seat separation / N0 / external aletheia disclosure
    readme_txt = (REPO / "README.md").read_text(encoding="utf-8")
    checks["r7_r8_r9_readme_complete"] = (
        "Author Seat" in readme_txt
        and "Independent Clean-Room Verifier Seat" in readme_txt
        and "not merged to `main` and not vendored" in readme_txt
        and "No machine-verified cross-repository bridge is claimed" in readme_txt
        and "392/392" in readme_txt
        and "2.42e-17" not in readme_txt
        and "3.142714" not in readme_txt
    )

    link_re = re.compile(r"\[[^\]]+\]\(([^)]+)\)")
    broken_links = 0
    for md in sorted(REPO.rglob("*.md")):
        if ".git" in md.parts:
            continue
        txt = md.read_text(encoding="utf-8")
        for m in link_re.finditer(txt):
            target = m.group(1).strip()
            if target.startswith(("http://", "https://", "#", "mailto:")):
                continue
            rel = target.split("#", 1)[0]
            if rel and not (md.parent / rel).exists():
                broken_links += 1
    checks["all_markdown_relative_links_valid"] = broken_links == 0

    # 7. Fresh /tmp clone fail-closed tamper check + missing --corpus-dir check
    with tempfile.TemporaryDirectory(prefix="chk091_") as td:
        clone = Path(td) / "clone"
        subprocess.run(["git", "clone", "--quiet", str(REPO), str(clone)], check=True)
        r_ok = subprocess.run([sys.executable, "-I", "-B", "-W", "error", str(clone / "verify_all_standalone.py")], capture_output=True)
        r_miss = subprocess.run([sys.executable, "-I", "-B", "-W", "error", str(clone / "verify_all_standalone.py"), "--live"], capture_output=True)
        tamper_all_caught = True
        for rel in (
            "fetch_corpora.py",
            "PREREGISTERED_HYPOTHESES.md",
            "arabic-continuum/arabic_continuum_certificate.json",
            "arabic-lexicon/arabic_lexicon_certificate.json",
            "polymath-lineage/bayt_al_hikma_polymath_certificate.json",
            "veins-and-branches/bayt_al_hikma_veins_certificate.json",
        ):
            fp = clone / rel
            orig = fp.read_bytes()
            fp.write_bytes(orig + b"\n")
            rt = subprocess.run([sys.executable, "-I", "-B", "-W", "error", str(clone / "verify_all_standalone.py")], capture_output=True)
            fp.write_bytes(orig)
            if rt.returncode == 0:
                tamper_all_caught = False
        checks["clone_offline_ok_and_live_missing_fails_closed"] = (r_ok.returncode == 0 and r_miss.returncode != 0)
        checks["clone_all_6_tampers_caught"] = tamper_all_caught

    overall = all(checks.values())
    out = {
        "audit_id": "AUDIT-096R",
        "repo_head": head,
        "draft_sha256": _sha256_file(DRAFT),
        "checks_passed": sum(1 for v in checks.values() if v),
        "checks_total": len(checks),
        "overall_clean": overall,
        "checks": checks,
    }
    sys.stdout.write(json.dumps(out, indent=2, sort_keys=True) + "\n")
    return 0 if overall else 1


if __name__ == "__main__":
    raise SystemExit(main())
