"""
Track S192 Verification Orchestrator (`KG-S192-1`, `KG-S192-2`, `KG-S192-3`, `KG-S192-4`).

Zero-dependency Python 3 stdlib. Zero bare asserts, zero float literals,
ancestor-safe O_NOFOLLOW + fstat file reads, 3x -I bit-identical deterministic output,
CPU-only (Python <= 512 MiB; standalone Lean 4.36.0 compiler <= 1024 MiB).
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import tempfile
from typing import Any

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

from cs09_small_index_detector import run_cs09_benchmark_suite, s2_int, v2_int, weighted_catalan_dp
from lean_public_coverage_auditor import (
    STANDARD_LEAN_AXIOMS,
    audit_lean_project_coverage,
    extract_public_theorems,
    extract_verify_axioms_targets,
    parse_lean_axiom_audit_log,
    run_tamper_rejection_suite,
    scan_lean4_text,
    strip_lean4_comments_and_strings,
)
from s192_exact_oracles import run_all_exact_oracles
from s192_safe_io import check_dir_nofollow, parse_strict_json_nofollow, read_regular_utf8_nofollow, require_ok, write_lf_text


def check_s192_companion_lean(
    *,
    run_live_compiler: bool = False,
    rss_out: dict[str, int] | None = None,
) -> dict[str, Any]:
    """Audit S192ExactCompanion.lean statically and optionally via live Lean 4.36.0."""
    lean_path = TRACK_DIR / "S192ExactCompanion.lean"
    src, sha = read_regular_utf8_nofollow(lean_path)
    scan = scan_lean4_text(src, label="S192ExactCompanion.lean", require_zero_mathlib=True)
    require_ok(scan["clean"] is True, "COMPANION_LEAN_SCAN_FAIL", f"findings={scan['findings']}")

    cleaned = strip_lean4_comments_and_strings(src)
    public_thms = sorted(extract_public_theorems(cleaned))
    printed = sorted(extract_verify_axioms_targets(cleaned))
    require_ok(
        len(public_thms) > 0 and public_thms == printed,
        "COMPANION_COVERAGE_MISMATCH",
        f"pub={public_thms} vs printed={printed}",
    )

    out: dict[str, Any] = {
        "file": "S192ExactCompanion.lean",
        "sha256": sha,
        "static_scan_clean": True,
        "static_header_verified": True,
        "zero_mathlib": True,
        "public_theorem_count": len(public_thms),
        "public_theorems": public_thms,
        "coverage_100_percent": True,
    }
    if "zero Classical.choice" in src:
        require_ok(
            not any(tok in cleaned for tok in ("Classical.choice", "Classical.em", "Classical.choose", "Classical.propDecidable")),
            "COMPANION_STATIC_CLASSICAL_ERR",
            "header claims zero Classical.choice, found Classical token statically",
        )
    if run_live_compiler:
        lean_bin = shutil.which("lean")
        require_ok(lean_bin is not None, "LEAN_NOT_FOUND", "lean binary not on PATH")
        with tempfile.TemporaryDirectory(prefix="s192_comp_rss_") as td:
            out_p = Path(td) / "out.txt"
            err_p = Path(td) / "err.txt"
            with out_p.open("wb") as fo, err_p.open("wb") as fe:
                c_proc = subprocess.Popen([str(lean_bin), str(lean_path)], stdout=fo, stderr=fe)
                try:
                    _, c_status, c_ru = os.wait4(c_proc.pid, 0)
                    c_rc = os.waitstatus_to_exitcode(c_status)
                    c_proc.returncode = c_rc
                finally:
                    if c_proc.returncode is None:
                        c_proc.kill()
                        c_proc.wait()
            proc_stdout = out_p.read_text(encoding="utf-8")
            proc_stderr = err_p.read_text(encoding="utf-8")
        if rss_out is not None:
            rss_out["companion_lean_rss_kib"] = int(c_ru.ru_maxrss)
        require_ok(c_rc == 0, "COMPANION_COMPILE_FAIL", proc_stderr + proc_stdout)
        require_ok("warning:" not in (proc_stdout + proc_stderr).lower(), "COMPANION_WARNINGS", proc_stdout + proc_stderr)

        parsed_log = parse_lean_axiom_audit_log(proc_stdout, allowed_axioms=STANDARD_LEAN_AXIOMS)
        require_ok(parsed_log["clean"] is True, "COMPANION_FORBIDDEN_AX", f"{parsed_log}")
        require_ok(
            sorted(parsed_log["audited_map"].keys()) == public_thms,
            "COMPANION_AXIOM_SET_MISMATCH",
            f"audited={sorted(parsed_log['audited_map'].keys())} vs pub={public_thms}",
        )
        classical_thms = [k for k, ax in parsed_log["audited_map"].items() if "Classical.choice" in ax]
        if "zero Classical.choice" in src:
            require_ok(
                len(classical_thms) == 0,
                "COMPANION_HEADER_TRUTH_ERR",
                f"header claims zero Classical.choice, found: {classical_thms}",
            )

        ver_proc = subprocess.run([str(lean_bin), "--version"], capture_output=True, text=True, check=False)
        out["live_lean_compiled"] = True
        out["kernel_verified"] = True
        out["live_lean_version"] = ver_proc.stdout.strip()
        out["live_axiom_lines_verified"] = parsed_log["audited_count"]
        out["live_zero_axiom_theorems"] = parsed_log["zero_axiom_count"]
        out["live_classical_choice_theorems"] = len(classical_thms)
        out["live_axiom_breakdown"] = parsed_log["axiom_breakdown"]
        out["live_per_theorem_axioms"] = parsed_log["audited_map"]
    else:
        out["live_lean_compiled"] = False
        out["kernel_verified"] = False
        out["live_lean_mode"] = "static_non_kernel_in_default_json"
    return out


def audit_portal_checkouts(portal_root: Path) -> dict[str, Any]:
    """Audit cloned public checkouts of Portals 231, 232, and 233 using ancestor-safe I/O."""
    check_dir_nofollow(portal_root)

    # Portal 231: 0thernes/ultrametrica
    u_root = portal_root / "ultrametrica"
    u_lean = u_root / "lean"
    check_dir_nofollow(u_root)
    check_dir_nofollow(u_lean)
    check_dir_nofollow(u_lean / "UltrametricaProofs")

    cov_files = [f for f in sorted((u_lean / "UltrametricaProofs").rglob("*.lean")) if f.name != "Spec.lean"] + [
        u_lean / "Solution.lean"
    ]
    scan_only_files = [
        u_lean / "UltrametricaProofs.lean",
        u_lean / "UltrametricaProofs" / "Spec.lean",
        u_lean / "SolutionBridge.lean",
    ]
    u_cov = audit_lean_project_coverage(
        u_lean,
        proof_files=cov_files,
        verify_axioms_path=u_lean / "VerifyAxioms.lean",
        audit_log_path=u_root / "results" / "lean4-audit.txt",
        comparator_json_path=u_lean / "comparator.json",
        scan_only_files=scan_only_files,
        require_zero_mathlib=True,
        allow_unbound_static_audit=True,
        allow_context_decls=True,
    )
    require_ok(u_cov["passed"] is True, "ULTRAMETRICA_AUDIT_FAIL", f"failed: {u_cov}")

    claims_txt, _ = read_regular_utf8_nofollow(u_root / "CLAIMS.md")
    lim_txt, _ = read_regular_utf8_nofollow(u_root / "LIMITATIONS.md")
    lic_txt, _ = read_regular_utf8_nofollow(u_root / "LICENSE")
    ver_txt, _ = read_regular_utf8_nofollow(u_root / "VERSION")
    claims_clean = (
        "0 / 1,900" in claims_txt
        and "250 audited declarations" in claims_txt
        and "Quantum Gravity Engine" not in claims_txt
        and "C-ATLAS" in claims_txt
    )
    u_wording_ok = (
        claims_clean
        and "0 / 1,900" in lim_txt
        and "completely withdrawn" in lim_txt
        and "NON-COMMERCIAL" in lic_txt
        and ver_txt.strip() == "1.8.1"
    )
    require_ok(u_wording_ok, "ULTRAMETRICA_SCOPE_DOC", "CLAIMS/LIMITATIONS/LICENSE/VERSION check failed")

    # Portal 232: KenWuqianghao/kenwu-lab (morse-link-2adic-conjecture-v1)
    k_dir = portal_root / "kenwu-lab" / "results" / "morse-link-2adic-conjecture"
    check_dir_nofollow(k_dir)
    gaogu_src, gaogu_sha = read_regular_utf8_nofollow(k_dir / "lean" / "GaoGu412.lean")
    gaogu_scan = scan_lean4_text(gaogu_src, label="GaoGu412.lean", require_zero_mathlib=False, allow_context_decls=True)
    require_ok(gaogu_scan["clean"] is True, "KENWU_LEAN_SCAN_FAIL", f"{gaogu_scan}")
    require_ok(
        any(imp == "Mathlib" or imp.startswith("Mathlib.") for imp in gaogu_scan["mathlib_imports"]),
        "KENWU_MATHLIB_EXPECTED",
        "expected Mathlib import",
    )
    require_ok("decide +kernel" in gaogu_src, "KENWU_DECIDE_KERNEL", "expected decide +kernel")

    exp_json = parse_strict_json_nofollow(k_dir / "data" / "expected.json", allow_float=False)
    c_seq = weighted_catalan_dp(lambda _h: 1, 20)
    l2_seq = weighted_catalan_dp(lambda h: (2 * h + 1) ** 4, 20)
    exp_values = exp_json.get("values", {})
    exp_exact = isinstance(exp_values, dict) and len(exp_values) > 0
    for k_str, row in exp_values.items():
        n_idx = int(k_str)
        diff = l2_seq[n_idx] - c_seq[n_idx]
        v2_val = v2_int(diff)
        lc_ok = str(l2_seq[n_idx]) == row["L"] and str(c_seq[n_idx]) == row["C"]
        vals_ok = v2_val == row["v2"] and s2_int(n_idx) == row["s2"]
        d_ok = v2_val - s2_int(n_idx) == row["d"]
        require_ok(lc_ok, "KENWU_EXP_LC", k_str)
        require_ok(vals_ok, "KENWU_EXP_VALS", k_str)
        require_ok(d_ok, "KENWU_EXP_D", k_str)
        exp_exact = exp_exact and lc_ok and vals_ok and d_ok

    # Portal 233: openai/math
    o_root = portal_root / "openai-math"
    check_dir_nofollow(o_root)
    spec_law_path = o_root / "lean" / "OAI" / "LinearAlgebra" / "SpectralBooks" / "SpectralFlatLaw.lean"
    exact_exp_path = o_root / "lean" / "OAI" / "LinearAlgebra" / "SpectralBooks" / "ExactExponent.lean"
    sl_src, sl_sha = read_regular_utf8_nofollow(spec_law_path)
    ee_src, ee_sha = read_regular_utf8_nofollow(exact_exp_path)
    sl_scan = scan_lean4_text(sl_src, label="SpectralFlatLaw.lean", require_zero_mathlib=False, allow_context_decls=True)
    ee_scan = scan_lean4_text(ee_src, label="ExactExponent.lean", require_zero_mathlib=False, allow_context_decls=True)
    oai_scans_clean = bool(sl_scan["clean"] and ee_scan["clean"])
    require_ok(oai_scans_clean, "OPENAI_LEAN_SCAN_FAIL", "unexpected trust escape")
    require_ok("CATZero" in sl_src and "meanWidth" in sl_src, "OPENAI_SPECTRAL_SYMBOLS", "missing CATZero/meanWidth")
    require_ok("(9 : ℝ) / 4" in ee_src and "(1 : ℝ) / 2" in ee_src, "OPENAI_EXACT_EXP_SYMBOLS", "missing 9/4 or 1/2")

    conseq_tex, _ = read_regular_utf8_nofollow(
        o_root / "preprints" / "The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026" / "build" / "consequences.tex"
    )
    oam_intro_tex, _ = read_regular_utf8_nofollow(
        o_root / "preprints" / "The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026" / "build" / "intro.tex"
    )
    oam_cor_tight_present = "cor:tight" in oam_intro_tex and "cor:rectangular" in oam_intro_tex
    require_ok(oam_cor_tight_present, "OPENAI_COR_LABELS", "missing cor:tight/rectangular")
    require_ok("2^{18}" in conseq_tex and "2^{17}" in conseq_tex, "OPENAI_SUN_REF", "missing Sun 2^17 vs 2^18")

    u_cmp = u_cov["comparator_summary"] or {}
    u_audit_log = u_cov["audit_log_summary"] or {}
    u_perm_ax_enforced = bool(u_cmp.get("valid")) and len(u_cmp.get("axiom_violations", ["_"])) == 0
    u_sig_parity_ok = (
        bool(u_cmp.get("valid"))
        and len(u_cmp.get("signature_mismatches", ["_"])) == 0
        and len(u_cmp.get("definition_mismatches", ["_"])) == 0
    )
    gaogu_uses_mathlib4 = any(imp == "Mathlib" or imp.startswith("Mathlib.") for imp in gaogu_scan["mathlib_imports"])
    gaogu_uses_decide_kernel = "decide +kernel" in gaogu_src

    return {
        "portal_231_ultrametrica": {
            "version": ver_txt.strip(),
            "verification_mode": u_cov["verification_mode"],
            "kernel_verified": u_cov["kernel_verified"],
            "non_kernel_static_only": u_cov["non_kernel_static_only"],
            "audit_log_binding_status": u_cov["audit_log_binding_status"],
            "audit_log_binding_valid": u_cov["audit_log_binding_valid"],
            "public_theorems_100_percent": u_cov["coverage_100_percent"],
            "public_theorem_count": u_cov["public_theorem_count"],
            "solution_bridge_public_theorems": u_cov["extra_module_public_theorem_count"],
            "verify_axioms_count": u_cov["verify_axioms_count"],
            "audit_log_count": u_audit_log.get("audited_count", 0),
            "zero_axiom_count": u_audit_log.get("zero_axiom_count", 0),
            "comparator_targets": u_cmp.get("target_count", 0),
            "comparator_permitted_axioms_enforced": u_perm_ax_enforced,
            "comparator_signature_parity_verified": u_sig_parity_ok,
            "zero_mathlib": u_cov["zero_mathlib"],
            "claims_and_limitations_clean": u_wording_ok,
        },
        "portal_232_kenwu_lab": {
            "gaogu_lean_sha256": gaogu_sha,
            "gaogu_scan_clean": gaogu_scan["clean"],
            "uses_mathlib4": gaogu_uses_mathlib4,
            "uses_decide_kernel": gaogu_uses_decide_kernel,
            "expected_json_exact_match": exp_exact,
        },
        "portal_233_openai_math": {
            "spectral_flat_law_sha256": sl_sha,
            "exact_exponent_sha256": ee_sha,
            "lean_scans_clean": oai_scans_clean,
            "oam_cor_tight_verified_present": oam_cor_tight_present,
            "lean_compilation_status": "uncompiled_source_wrt_mathlib_lean_4_34_1",
        },
    }


def compute_kill_gate_verdicts(
    oracles: dict[str, Any],
    cs09_res: dict[str, Any],
    lean_tamper: dict[str, Any],
    companion: dict[str, Any],
    *,
    run_live_lean: bool = False,
) -> dict[str, str]:
    """Derive KG-S192-1..4 verdicts dynamically from sub-check results (never hardcoded PASS)."""
    kg1_ok = (
        oracles.get("kg1_ultrametrica_oracles", {}).get("status") == "PASS"
        and lean_tamper.get("status") == "PASS"
        and lean_tamper.get("mutants_killed", 0) == lean_tamper.get("mutants_tested", -1)
        and companion.get("static_scan_clean") is True
        and companion.get("coverage_100_percent") is True
        and (not run_live_lean or companion.get("live_lean_compiled") is True)
    )
    kg2_ok = (
        oracles.get("kg2_kenwu_oracles", {}).get("status") == "PASS"
        and cs09_res.get("status") == "PASS"
    )
    kg3_ok = oracles.get("kg3_openai_w12_obs3", {}).get("status") == "PASS"
    kg4_ok = oracles.get("kg4_sop16_f0", {}).get("status") == "PASS"
    return {
        "KG-S192-1": "PASS" if kg1_ok else "FAIL",
        "KG-S192-2": "PASS" if kg2_ok else "FAIL",
        "KG-S192-3": "PASS" if kg3_ok else "FAIL",
        "KG-S192-4": "PASS" if kg4_ok else "FAIL",
    }


def run_verification(
    *,
    run_live_lean: bool = False,
    portal_root: Path | None = None,
    rss_out: dict[str, int] | None = None,
) -> dict[str, Any]:
    """Execute full Track S192 exact verification across KG-S192-1..4."""
    prereg = parse_strict_json_nofollow(TRACK_DIR / "PREREG_W22_S192_P231_MATH.json", allow_float=False)
    require_ok(prereg["prereg_id"] == "PREREG-W22-S192-P231-MATH", "PREREG_ID_ERR", "bad prereg_id")

    oracles = run_all_exact_oracles()
    cs09_res = run_cs09_benchmark_suite()
    lean_tamper = run_tamper_rejection_suite(run_live_lean=run_live_lean)
    companion = check_s192_companion_lean(run_live_compiler=run_live_lean, rss_out=rss_out)
    verdicts = compute_kill_gate_verdicts(oracles, cs09_res, lean_tamper, companion, run_live_lean=run_live_lean)
    all_passed = all(v == "PASS" for v in verdicts.values())
    require_ok(all_passed, "VERIFICATION_GATE_FAILED", f"gate verdicts={verdicts}")

    payload: dict[str, Any] = {
        "schema": "aletheia.stage1_verdict.v1",
        "track_id": "TRACK-S192",
        "queue_ids": ["EXP-Q84c"],
        "prereg_id": prereg["prereg_id"],
        "oracle_class": "exact",
        "overall_verdict": "PASS" if all_passed else "FAIL",
        "novelty_tags": {
            "upstream_p231a_b_c_theorems": "N0",
            "cs09_small_index_detector_and_lean_coverage_auditor": "N1",
            "pure_q_oracles_w12_obs3_closure_and_pure_init_companion": "N1",
        },
        "compute_constraints": {
            "cpu_only": True,
            "cuda_visible_devices": "",
            "max_python_ram_mib": 512,
            "max_lean_compiler_ram_mib": 1024,
            "zero_pytorch": True,
            "zero_claude": True,
            "float_literals_allowed": 0,
            "bare_asserts_allowed": 0,
            "weights_in_expedition": 0,
        },
        "kill_gates": {
            "KG-S192-1": {
                "verdict": verdicts["KG-S192-1"],
                "oracles": oracles["kg1_ultrametrica_oracles"],
                "lean_tamper_rejection": lean_tamper,
            },
            "KG-S192-2": {
                "verdict": verdicts["KG-S192-2"],
                "oracles": oracles["kg2_kenwu_oracles"],
                "cs09_detector": cs09_res,
            },
            "KG-S192-3": {
                "verdict": verdicts["KG-S192-3"],
                "oracles": oracles["kg3_openai_w12_obs3"],
                "w12_obs3_status": "CLOSED_AS_LOWER_BOUND_ANCHOR",
            },
            "KG-S192-4": {
                "verdict": verdicts["KG-S192-4"],
                "oracles": oracles["kg4_sop16_f0"],
            },
        },
        "companion_pure_init_lean": companion,
    }
    if portal_root is not None:
        payload["live_portal_checkout_audit"] = audit_portal_checkouts(portal_root)

    det_bytes = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["deterministic_payload_sha256"] = hashlib.sha256(det_bytes).hexdigest()
    return payload


def _cli_verify_all() -> int:
    parser = argparse.ArgumentParser(description="Track S192 Full Exact Verification Orchestrator.")
    parser.add_argument("--json", action="store_true", help="Print canonical deterministic JSON")
    parser.add_argument("--live-lean", action="store_true", help="Run live Lean 4.36.0 compiler checks")
    parser.add_argument("--portal-root", type=Path, help="Optional directory containing cloned portals")
    parser.add_argument("--write-verdict", type=Path, help="Write STAGE1_VERDICT.json with SHA-256 manifest")
    args = parser.parse_args()

    rss_telemetry: dict[str, int] = {}
    res = run_verification(run_live_lean=args.live_lean, portal_root=args.portal_root, rss_out=rss_telemetry)
    if args.write_verdict is not None:
        manifest: dict[str, str] = {}
        tracked_files = (
            "PREREG_W22_S192_P231_MATH.json",
            "s192_safe_io.py",
            "cs09_small_index_detector.py",
            "lean_public_coverage_auditor.py",
            "s192_exact_oracles.py",
            "s192_verify_all.py",
            "test_s192_exact.py",
            "S192ExactCompanion.lean",
        )
        for fn in tracked_files:
            p = TRACK_DIR / fn
            _, digest = read_regular_utf8_nofollow(p)
            manifest[fn] = digest
        res["artifact_sha256s"] = manifest

        py_kib = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        companion_kib = rss_telemetry.get("companion_lean_rss_kib", 0) if args.live_lean else 0
        all_child_kib = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss if args.live_lean else 0
        res["host_rss_telemetry"] = {
            "python_self_max_rss_kib": py_kib,
            "python_self_max_rss_mib_exact": str(Fraction(py_kib, 1024)),
            "lean_child_max_rss_kib": companion_kib,
            "lean_child_max_rss_mib_exact": str(Fraction(companion_kib, 1024)),
            "negative_import_lean_tamper_max_rss_kib": all_child_kib,
            "negative_import_lean_tamper_max_rss_mib_exact": str(Fraction(all_child_kib, 1024)),
            "python_within_512_mib": py_kib <= 512 * 1024,
            "lean_within_1024_mib": companion_kib <= 1024 * 1024,
        }
        write_lf_text(args.write_verdict, json.dumps(res, indent=2, sort_keys=True) + "\n")

    if args.json:
        print(json.dumps(res, sort_keys=True))
    else:
        kg = res["kill_gates"]
        print(
            f"TRACK-S192 PASS | KG1={kg['KG-S192-1']['verdict']} "
            f"KG2={kg['KG-S192-2']['verdict']} "
            f"KG3={kg['KG-S192-3']['verdict']} "
            f"KG4={kg['KG-S192-4']['verdict']} "
            f"det_sha256={res['deterministic_payload_sha256'][:16]}..."
        )
    return 0


if __name__ == "__main__":
    sys.exit(_cli_verify_all())
