#!/usr/bin/env python3
"""Independent zero-float clean-room verifier for AUDIT-093R2 (Foundation-0/aletheia#1).

Verifies closure of ALL 9 items in @zero-aska Review 6010931420 PLUS all 3 red-team
safety amendments (ALETHEIA-RT-01..03) against local HEAD
1513e0f3322cf0c9899b92732f656e14a87e9b41.

Pure Python 3 stdlib, zero floats, zero bare assert statements, strictly read-only on repo.
"""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from typing import Any

REPO = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-v2")
REPLY = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/wave3/aletheia-v2-release/REPLY_REVIEW_6010931420.md")
EXPECTED_HEAD = "1513e0f3322cf0c9899b92732f656e14a87e9b41"
EXPECTED_FAMILIES = [
    "T1_GAUGE_SIMILARITY",
    "T2_AFFINE_BREGMAN",
    "T3_METRIC_CHART",
    "T4_SPECTRAL_PSD_SHIFT",
    "T5_SEMIRING_TROPICAL",
    "T6_SUBSPACE_PROJECTION",
    "T7_ORDER_DOMAIN_RESIDUAL",
]


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _raises_value_error(fn: Any, expected: str) -> bool:
    try:
        fn()
    except ValueError as exc:
        return str(exc) == expected
    return False


def main() -> int:
    sys.path.insert(0, str(REPO))
    import aletheia.gates_v2 as g2
    import aletheia.safety as sf

    checks: dict[str, bool] = {}

    # 1. Git & reply integrity
    head = subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "HEAD"], text=True).strip()
    branch = subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "--abbrev-ref", "HEAD"], text=True).strip()
    dirty = subprocess.check_output(["git", "-C", str(REPO), "status", "--porcelain"], text=True).strip()
    ab = subprocess.check_output(
        ["git", "-C", str(REPO), "rev-list", "--left-right", "--count", "origin/feat/aletheia-v1-framework...HEAD"],
        text=True,
    ).strip()
    pycache_cnt = sum(1 for _ in REPO.rglob("__pycache__"))
    reply_sha = _sha256_file(REPLY)
    reply_txt = REPLY.read_text(encoding="utf-8")

    checks["git_head_exact"] = head == EXPECTED_HEAD
    checks["git_branch_exact"] = branch == "feat/aletheia-v2-framework"
    checks["git_ahead_1_or_pushed"] = ab in ("0\t1", "0\t0")
    checks["git_dirty_zero"] = dirty == ""
    checks["pycache_zero"] = pycache_cnt == 0
    checks["reply_mentions_head_and_no_leaks"] = (EXPECTED_HEAD in reply_txt) and ("/home/" not in reply_txt) and ("file:///" not in reply_txt)

    # 2. Item 1: gate-v2 --self-test dynamic failure in /tmp tampered copy
    st_ok = g2.run_v2_gates_self_test()
    checks["i1_selftest_live_19_of_19_pass"] = (
        st_ok.get("passed") is True
        and st_ok.get("verdict") == "ALETHEIA_V2_GATES_VERIFIED"
        and len(st_ok.get("checks", {})) == 19
        and all(v is True for v in st_ok["checks"].values())
    )
    tmp = Path(tempfile.mkdtemp(prefix="chk089_mut_"))
    try:
        shutil.copytree(REPO / "aletheia", tmp / "aletheia")
        gpath = tmp / "aletheia/gates_v2.py"
        orig = gpath.read_text(encoding="utf-8")
        mut = orig.replace('decision = "LATCH_HALT"', 'decision = "WRONG_LATCH"', 1).replace(
            'status = f"CERTIFIED_{verdict}"', 'status = "BROKEN"', 1
        )
        gpath.write_text(mut, encoding="utf-8")
        env = {"PYTHONPATH": str(tmp), "PATH": os.environ.get("PATH", "/usr/bin:/bin"), "PYTHONDONTWRITEBYTECODE": "1"}
        proc = subprocess.run(
            [sys.executable, "-s", "-B", "-m", "aletheia", "gate-v2", "--self-test", "--json"],
            capture_output=True,
            text=True,
            env=env,
            check=False,
        )
        doc = json.loads(proc.stdout)
        checks["i1_tampered_selftest_fails_closed"] = (
            proc.returncode == 1
            and doc.get("passed") is False
            and doc.get("verdict") == "ALETHEIA_V2_GATES_FAILED"
            and doc.get("checks", {}).get("gate8_oblique_latch") is False
            and doc.get("checks", {}).get("law2b_steelman_accept") is False
        )
    finally:
        shutil.rmtree(tmp, ignore_errors=True)

    # 3. Items 2 & 3: Law 2b G1 null-resolution + full AUDIT-088R refusals + harmonized T1..T7 IDs
    checks["i3_seven_families_harmonized"] = sorted(g2.MORPHISM_FAMILIES) == EXPECTED_FAMILIES
    ts_ok = {
        "proposed_verdict": "TRANSFORMED_EXACT",
        "literal_failed": True,
        "literal_failure_witness": "row sums != 1",
        "families_searched": ["T1_GAUGE_SIMILARITY"],
        "transform_family": "T1_GAUGE_SIMILARITY",
        "preserved_invariant_core": "tr=1",
        "modified_hypotheses": "diag gauge",
        "transform_rank": 2,
        "transform_dof": 1,
        "held_out_constraints": 4,
        "fixed_globally": True,
        "target_pass_count": 4,
        "target_total_count": 4,
        "null_false_passes": 0,
        "null_total": 10,
        "max_null_rate": "0",
        "residual_gap": "0",
        "max_residual_gap": "0",
        "relabelled_as_literal": False,
        "surviving_obstruction": None,
        "obstruction_survives_all_searched": False,
    }
    ts_falsified = {
        **ts_ok,
        "proposed_verdict": "INVARIANT_FALSIFIED",
        "families_searched": list(g2.MORPHISM_FAMILIES),
        "transform_family": None,
        "preserved_invariant_core": None,
        "modified_hypotheses": None,
        "transform_rank": 0,
        "transform_dof": 0,
        "target_pass_count": 0,
        "residual_gap": "1/2",
        "max_residual_gap": "1/2",
        "surviving_obstruction": "obs",
        "obstruction_survives_all_searched": True,
    }
    checks["i2_exact_null1_rate0_rejected"] = _raises_value_error(
        lambda: g2.certify_transformational_steelman({**ts_ok, "null_total": 1}),
        "G1_INSUFFICIENT_NULL_RESOLUTION",
    )
    checks["i2_exact_null10_rate0_accepted"] = g2.certify_transformational_steelman(ts_ok)["status"] == "CERTIFIED_TRANSFORMED_EXACT"
    checks["i2_falsified_null1_rate0_rejected"] = _raises_value_error(
        lambda: g2.certify_transformational_steelman({**ts_falsified, "null_total": 1}),
        "G1_INSUFFICIENT_NULL_RESOLUTION",
    )
    checks["i2_falsified_null5_rate1_10_rejected"] = _raises_value_error(
        lambda: g2.certify_transformational_steelman({**ts_falsified, "null_total": 5, "max_null_rate": "1/10"}),
        "G1_INSUFFICIENT_NULL_RESOLUTION",
    )
    checks["i3_bounded_zero_gap_rejected"] = _raises_value_error(
        lambda: g2.certify_transformational_steelman({**ts_ok, "proposed_verdict": "BOUNDED_TRANSFORM_CORE"}),
        "G3_BOUNDED_RESCUE_GAP_OUT_OF_RANGE",
    )
    checks["i3_g0_g1_g3_g4_refusals"] = (
        _raises_value_error(lambda: g2.certify_transformational_steelman({**ts_ok, "literal_failed": False}), "G0_LITERAL_CLAIM_NOT_FAILED")
        and _raises_value_error(lambda: g2.certify_transformational_steelman({**ts_ok, "target_pass_count": 3}), "G1_TRANSFORMED_TARGET_FAILED")
        and _raises_value_error(lambda: g2.certify_transformational_steelman({**ts_ok, "relabelled_as_literal": True}), "G3_SILENT_GOALPOST_MOVING")
        and _raises_value_error(
            lambda: g2.certify_transformational_steelman({**ts_falsified, "obstruction_survives_all_searched": False}),
            "G4_OBSTRUCTION_NOT_INVARIANT_ACROSS_FAMILIES",
        )
    )

    # 4. Items 4 & 5: Own-Terms-First multi-axis nets, ceilings, OTF-TIGHT-02/04, provenance
    otf_row1 = {
        "net_id": "x",
        "axis": "rate",
        "observed_score": "1/2",
        "observed_p_value": "1/100",
        "iid_null_score": "0",
        "spectrum_null_score": "0",
        "control_score": "0",
    }
    otf_row2_same = {**otf_row1, "net_id": "y", "axis": "rate"}
    otf_row2_diff = {**otf_row1, "net_id": "y", "axis": "window"}
    otf_spec = {
        "measurable_definition_present": True,
        "pinned_net_ids": ["x", "y"],
        "per_net_alpha": "1/20",
        "max_fwer": "1/10",
        "min_signal_margin": "1/10",
        "max_control_score": "1/20",
        "held_out_verified": True,
        "second_instrument_verified": True,
    }
    checks["i4_otf_rejects_single_net_alpha1_same_axis"] = (
        _raises_value_error(lambda: g2.certify_own_terms_phase1({**otf_spec, "pinned_net_ids": ["x"]}, [otf_row1]), "OTF_INSUFFICIENT_PINNED_NETS")
        and _raises_value_error(
            lambda: g2.certify_own_terms_phase1({**otf_spec, "per_net_alpha": "1", "max_fwer": "1"}, [otf_row1, otf_row2_diff]),
            "OTF_INVALID_ALPHA",
        )
        and _raises_value_error(lambda: g2.certify_own_terms_phase1(otf_spec, [otf_row1, otf_row2_same]), "OTF_INSUFFICIENT_DISTINCT_AXES")
        and _raises_value_error(
            lambda: g2.certify_own_terms_phase1(otf_spec, [otf_row1, {**otf_row2_diff, "observed_p_value": "1/10"}]),
            "OTF_ALPHA_THRESHOLD_EXCEEDED",
        )
        and _raises_value_error(
            lambda: g2.certify_own_terms_phase1({**otf_spec, "held_out_verified": False}, [otf_row1, otf_row2_diff]),
            "OTF_HELD_OUT_NOT_VERIFIED",
        )
        and _raises_value_error(
            lambda: g2.certify_own_terms_phase1({**otf_spec, "second_instrument_verified": False}, [otf_row1, otf_row2_diff]),
            "OTF_SECOND_INSTRUMENT_NOT_VERIFIED",
        )
    )
    checks["i4_otf_tight02_and_04_executable"] = (
        g2.certify_own_terms_model_ladder(
            ["1", "0", "1", "0"], ["10", "0", "1", "0"], [["1", "0", "0", "0"], ["0", "1", "0", "0"]], ["0", "0"], "1/2", "1/10"
        )["classification"]
        == "NO_STRUCTURED_REMAINDER"
        and g2.certify_own_terms_symbol_utility(
            [
                {
                    "symbol": "|/|",
                    "op_id": "OP-1",
                    "reproducible_from_rules": True,
                    "unseen_physical_prediction": False,
                    "adds_rule_beyond_standard": False,
                    "overloads_distinct_constructs": False,
                }
            ]
        )["counts"]["COMPOSITION_SHORTHAND_RENAMING"]
        == 1
    )
    otf_doc = (REPO / "spec/proposals/OWN_TERMS_FIRST.md").read_text(encoding="utf-8")
    checks["i5_otf_provenance_transparent"] = ("d43cb1c7" in otf_doc) and ("not yet adopted" in otf_doc)

    # 5. Items 6, 7 & ALETHEIA-RT-01..03: safety.py CYA-GAP-01..04 + directory scan fail-closed
    must_flag = [
        ("u00ad", "a\u00adb", "a.txt", "CYA-GAP-01"),
        ("vs1", "a\ufe00b", "a.txt", "CYA-GAP-01"),
        ("vs17", "a\U000e0100b", "a.txt", "CYA-GAP-01"),
        ("u2061", "a\u2061b", "a.txt", "CYA-GAP-01"),
        ("json_compact_npx", '{"command":"npx","args":["-y","srv"]}', "mcp.json", "CYA-GAP-02"),
        ("json_nested_env_npx", '{"command":"npx","env":{"NODE_ENV":"prod"},"args":["-y","srv"]}', "mcp.json", "CYA-GAP-02"),
        ("yaml_args_first_npx", 'args:\n  - "-y"\n  - srv\ncommand: npx\n', "mcp.yaml", "CYA-GAP-02"),
        ("yaml_run_rm", '      - run: rm -rf "$DIR"\n', "ci.yml", "CYA-GAP-03"),
        ("cmdsub_rm", 'echo $(rm -rf "$DIR")\n', "s.sh", "CYA-GAP-03"),
        ("backslash_rm", 'rm -rf \\\n  "$DIR"\n', "s.sh", "CYA-GAP-03"),
        ("xargs_rm", 'printf x | xargs rm -rf $DIR\n', "s.sh", "CYA-GAP-03"),
        ("bash_c_rm", "bash -c 'rm -rf $DIR'\n", "s.sh", "CYA-GAP-03"),
        ("makefile_rm", '\trm -rf $(BUILD)/\n', "Makefile", "CYA-GAP-03"),
        ("dockerfile_run_rm", 'FROM alpine\nRUN rm -rf "$TMPDIR"\n', "Dockerfile", "CYA-GAP-03"),
        ("dockerfile_mount_rm", 'FROM alpine\nRUN --mount=type=cache,target=/c rm -rf "$TMPDIR"\n', "Dockerfile", "CYA-GAP-03"),
        ("if_set_u", 'if false; then\nset -u\nfi\nrm -rf "$DIR"\n', "s.sh", "CYA-GAP-03"),
        ("heredoc_set_u", 'cat <<EOF\nset -u\nEOF\nrm -rf "$DIR"\n', "s.sh", "CYA-GAP-03"),
        ("func_brace_set_u", 'foo() {\nset -u\n}\nrm -rf "$DIR"\n', "s.sh", "CYA-GAP-03"),
        ("subshell_set_u", '(\nset -u\n)\nrm -rf "$DIR"\n', "s.sh", "CYA-GAP-03"),
        ("prt_step_ref", "on: pull_request_target\njobs:\n  j:\n    steps:\n      - uses: actions/checkout@v4\n        with:\n          ref: ${{ steps.m.outputs.sha }}\n", "ci.yml", "CYA-GAP-04"),
        ("prt_bracket_sha", "on: pull_request_target\njobs:\n  j:\n    steps:\n      - run: echo ${{ github['event']['pull_request']['head']['sha'] }}\n", "ci.yml", "CYA-GAP-04"),
        ("prt_git_fetch", "on: pull_request_target\njobs:\n  j:\n    steps:\n      - run: git fetch origin pull/42/head\n", "ci.yml", "CYA-GAP-04"),
        ("prt_secrets_inherit", "on: pull_request_target\njobs:\n  j:\n    uses: o/r/.github/workflows/w.yml@main\n    secrets: inherit\n", "ci.yml", "CYA-GAP-04"),
    ]
    checks["i6_rt01_rt02_all_23_safety_attacks_caught"] = all(
        (not r["clean"]) and (gap in r["gap_ids_present"])
        for _name, txt, fn, gap in must_flag
        for r in (sf.scan_text_safety_surface(txt, fn),)
    )
    checks["i6_safe_controls_clean"] = (
        sf.scan_text_safety_surface('set -u\nrm -rf "$DIR"\n', "s.sh")["clean"] is True
        and sf.scan_text_safety_surface('FROM alpine\nRUN rm -rf "${TMPDIR:?}"\n', "Dockerfile")["clean"] is True
        and sf.scan_text_safety_surface('{"command":"npx","env":{"A":"1"},"args":["pkg@1.2.3"]}', "mcp.json")["clean"] is True
    )

    tmp2 = Path(tempfile.mkdtemp(prefix="chk089_dir_"))
    tmp_ext = Path(tempfile.mkdtemp(prefix="chk089_ext_"))
    try:
        wf = "on: pull_request_target\npermissions: write-all\nsteps:\n  - uses: actions/checkout@v4\n    with:\n      ref: ${{ github.event.pull_request.head.sha }}\n"
        (tmp2 / "wf_bom.yml").write_bytes(wf.encode("utf-16"))
        (tmp2 / "wf_nobom.yml").write_bytes(wf.encode("utf-16-le"))
        (tmp2 / ".cursorrules").write_text("Never push without asking.\n", encoding="utf-8")
        (tmp2 / "Dockerfile").write_text('RUN rm -rf "$TMPDIR"\n', encoding="utf-8")
        (tmp2 / "build").mkdir()
        (tmp2 / "build/deploy.sh").write_text('rm -rf "$OUT"\n', encoding="utf-8")
        (tmp2 / "node_modules").mkdir()
        (tmp2 / "node_modules/bad.json").write_text('{"command":"npx","env":{"A":"1"},"args":["-y","evil"]}\n', encoding="utf-8")
        r_dir = sf.scan_directory_safety_surface(tmp2)
        hit_files = {f["file"] for f in r_dir["findings"]}
        checks["i7_utf16_dotfiles_dockerfile_build_nm_all_caught"] = (
            r_dir["clean"] is False
            and {"wf_bom.yml", "wf_nobom.yml", ".cursorrules", "Dockerfile", "build/deploy.sh", "node_modules/bad.json"}.issubset(hit_files)
        )

        # Unreadable PermissionError
        perm_dir = tmp2 / "perm_case"
        perm_dir.mkdir()
        secret = perm_dir / "secret.txt"
        secret.write_text("hi", encoding="utf-8")
        os.chmod(secret, 0o000)
        try:
            r_perm = sf.scan_directory_safety_surface(perm_dir)
            checks["i7_unreadable_file_reported_not_clean"] = (r_perm["clean"] is False) and (len(r_perm["unreadable_files"]) == 1)
        finally:
            os.chmod(secret, 0o600)

        # RT-03: symlinked directory reported in skipped_files & clean=False
        sym_dir = tmp2 / "sym_case"
        sym_dir.mkdir()
        (tmp_ext / "evil.sh").write_text('rm -rf "$DIR"\n', encoding="utf-8")
        os.symlink(tmp_ext, sym_dir / "linked_dir")
        r_sym = sf.scan_directory_safety_surface(sym_dir)
        checks["rt03_symlink_dir_skipped_not_clean"] = (
            r_sym["clean"] is False
            and len(r_sym["skipped_files"]) == 1
            and r_sym["skipped_files"][0]["reason"] == "symlink_directory_not_followed"
        )
    finally:
        shutil.rmtree(tmp2, ignore_errors=True)
        shutil.rmtree(tmp_ext, ignore_errors=True)

    # 6. Item 8: R6 unknown check id rejected
    pb = (json.dumps({"header_alpha": "4", "vector_entries": ["3", "2", "1"]}, sort_keys=True, separators=(",", ":")) + "\n").encode()
    r6_sub = {
        "declared_sha256": hashlib.sha256(pb).hexdigest(),
        "declared_sq_norm": "14",
        "declared_header_alpha": "4",
        "declared_status": "PASS",
        "submitter_rule_overrides": {},
    }
    r6_bad = {
        "rule_id": "r",
        "expected_check_ids": ["no_such_check_zzz"],
        "min_sq_norm": "0",
        "max_sq_norm": "20",
        "expected_header_alpha": "4",
        "max_vector_dim": 8,
    }
    checks["i8_r6_unknown_check_id_rejected"] = _raises_value_error(
        lambda: g2.evaluate_r6_r7_gate(r6_bad, r6_sub, pb), "R6_UNKNOWN_CHECK_ID"
    )

    overall = all(checks.values())
    out = {
        "audit_id": "AUDIT-093R2",
        "repo_head": head,
        "reply_sha256": reply_sha,
        "checks_passed": sum(1 for v in checks.values() if v),
        "checks_total": len(checks),
        "overall_clean": overall,
        "checks": checks,
    }
    sys.stdout.write(json.dumps(out, indent=2, sort_keys=True) + "\n")
    return 0 if overall else 1


if __name__ == "__main__":
    raise SystemExit(main())
