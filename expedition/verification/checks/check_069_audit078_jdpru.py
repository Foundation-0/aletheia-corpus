#!/usr/bin/env python3
"""Independent zero-shared-code SymPy + live-repo + adversarial red-team check for AUDIT-078.

Target: [REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round9/arm1-jdpru/
Read-only clones: [REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round9/repos/jdpru/
Zero bare asserts, zero floats in emitted JSON, 3-mode R4 deterministic.
"""

from __future__ import annotations

import csv
from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
from typing import Any
import xml.etree.ElementTree as ET
import zipfile

import sympy as sp

ARM1_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round9/arm1-jdpru")
REPOS_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round9/repos/jdpru")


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


def _verify_repos_and_cert(cert: dict[str, Any]) -> dict[str, Any]:
    body = {k: v for k, v in cert.items() if k != "certificate_sha256"}
    canon_sha = hashlib.sha256(
        json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("ascii")
    ).hexdigest()

    # Independently check all 8 artifact SHA-256 digests directly on disk
    digests_ok = 0
    for rel, exp in cert["artifact_sha256"].items():
        if hashlib.sha256((REPOS_DIR / rel).read_bytes()).hexdigest() == exp:
            digests_ok += 1

    # Independently parse vars_used_by_anesrake.xlsx
    ns = {"m": "http://schemas.openxmlformats.org/spreadsheetml/2006/main"}
    xlsx = REPOS_DIR / "CES-Accuracy-Analysis/tables_and_figures/input_tables/vars_used_by_anesrake.xlsx"
    with zipfile.ZipFile(xlsx, "r") as zf:
        sst = [
            "".join(t.text or "" for t in si.findall(".//m:t", ns))
            for si in ET.fromstring(zf.read("xl/sharedStrings.xml")).findall("m:si", ns)
        ]
        ws = ET.fromstring(zf.read("xl/worksheets/sheet1.xml"))
    rows = []
    for r in ws.findall(".//m:row", ns):
        vals = []
        for c in r.findall("m:c", ns):
            v = c.find("m:v", ns)
            if v is None or v.text is None:
                vals.append("")
            elif c.attrib.get("t") == "s":
                vals.append(sst[int(v.text)])
            else:
                vals.append(v.text)
        rows.append(vals)
    years = rows[0][1:]
    used_by_yr = {yr: sum(1 for r in rows[1:] if i < len(r) and r[i].strip() == "Used") for i, yr in enumerate(years, 1)}
    xlsx_matches = (used_by_yr == cert["pillar2_ces_accuracy_analysis"]["anesrake_used_by_year"])

    # Independently verify 7/7 README-vs-CSV drifts against headline_by_variant.csv & README.md
    with open(REPOS_DIR / "CES-Accuracy-Analysis/sensitivity_analyses/results/headline_by_variant.csv") as f:
        csv_rows = {r["macro"].strip(): r for r in csv.DictReader(f)}
    readme_txt = (REPOS_DIR / "CES-Accuracy-Analysis/sensitivity_analyses/README.md").read_text(encoding="utf-8")
    readme_anchors_ok = all(
        needle in readme_txt
        for needle in ("This folder is untracked.", "| 9.5 / 8.2 |", ".113 (.089)", "−.016 (.701)", "−1.1 / +0.3", "| 1.2 |")
    )
    a2_csv_ok = (
        csv_rows["TrendSecMatchBeta"]["base"] == "0.111"
        and csv_rows["TrendSecMatchBeta"]["A2_named_only"] == "-0.030"
        and csv_rows["TrendSecWtdBeta"]["base"] == "-0.019"
        and csv_rows["TrendSecWtdBeta"]["A2_named_only"] == "0.023"
    )

    return {
        "cert_zero_floats": not _has_any_float(cert),
        "cert_sha_match": (canon_sha == cert["certificate_sha256"]),
        "artifact_digests_ok": digests_ok,
        "artifact_digests_total": len(cert["artifact_sha256"]),
        "xlsx_anesrake_counts_match": xlsx_matches,
        "readme_drift_anchors_ok": readme_anchors_ok,
        "a2_named_only_csv_ok": a2_csv_ok,
    }


def _verify_sympy_pillar2(cert: dict[str, Any]) -> dict[str, Any]:
    p2 = cert["pillar2_ces_accuracy_analysis"]

    # 1. V103 Kish DEFF & n_eff (sample SD & population SD)
    N = sp.Integer(54535)
    sd = sp.Rational(131757, 100000)
    deff_samp = 1 + sd**2 * (N - 1) / N
    neff_samp = N / deff_samp
    deff_pop = 1 + sd**2
    neff_pop = N / deff_pop
    kish_ok = (
        p2["v103_2012_kish_sample_sd"]["deff"] == f"{deff_samp.p}/{deff_samp.q}"
        and p2["v103_2012_kish_sample_sd"]["n_eff"] == f"{neff_samp.p}/{neff_samp.q}"
        and p2["v103_2012_kish_pop_sd"]["deff"] == f"{deff_pop.p}/{deff_pop.q}"
        and p2["v103_2012_kish_pop_sd"]["n_eff"] == f"{neff_pop.p}/{neff_pop.q}"
    )

    # 2. Bhatia-Davis extremal DEFF across all 7 published caps
    caps = {
        "2006": (sp.Rational(0), sp.Rational(29, 10)),
        "2008": (sp.Rational(0), sp.Rational(65, 10)),
        "2010": (sp.Rational(0), sp.Rational(7)),
        "2012": (sp.Rational(1, 100000), sp.Rational(2000044, 100000)),
        "2014_2020": (sp.Rational(0), sp.Rational(15)),
        "2022": (sp.Rational(0), sp.Rational(155, 10)),
        "anesrake_cap": (sp.Rational(0), sp.Rational(5)),
    }
    bd_ok = all(
        p2["extremal_deff_bounds_by_cap"][k]["deff_max"] == f"{(1 + (1 - lo) * (hi - 1)).p}/{(1 + (1 - lo) * (hi - 1)).q}"
        for k, (lo, hi) in caps.items()
    )

    # 3. Small-domain cap=15 witness & orthogonal raking MSE inflation
    ws = [sp.Rational(15)] * 2 + [sp.Rational(5, 12)] * 48
    deff_sd = 50 * sum(w**2 for w in ws) / (sum(ws) ** 2)
    neff_sd = (sum(ws) ** 2) / sum(w**2 for w in ws)
    mse_unwt = sp.Rational(9) + sp.Rational(100, 50)
    mse_wt = sp.Rational(9) + sp.Rational(100, 50) * deff_sd
    dmse = mse_wt - mse_unwt
    sd_ok = (
        p2["small_domain_cap15_witness"]["deff"] == f"{deff_sd.p}/{deff_sd.q}" == "55/6"
        and p2["small_domain_cap15_witness"]["n_eff"] == f"{neff_sd.p}/{neff_sd.q}" == "60/11"
        and p2["orthogonal_raking_mse_inflation"]["mse_unweighted"] == f"{mse_unwt.p}/{mse_unwt.q}" == "11/1"
        and p2["orthogonal_raking_mse_inflation"]["mse_weighted"] == f"{mse_wt.p}/{mse_wt.q}" == "82/3"
        and p2["orthogonal_raking_mse_inflation"]["delta_mse"] == f"{dmse.p}/{dmse.q}" == "49/3"
    )

    # 4. Meng (2018) big-data paradox
    f_m, rho_m = sp.Rational(1, 100), sp.Rational(-1, 200)
    neff_meng = f_m / ((1 - f_m) * rho_m**2)
    eff_meng = neff_meng / 2300000
    meng_ok = (
        p2["meng_2018_big_data_paradox"]["n_eff_meng"] == f"{neff_meng.p}/{neff_meng.q}" == "40000/99"
        and p2["meng_2018_big_data_paradox"]["efficiency_ratio"] == f"{eff_meng.p}/{eff_meng.q}" == "2/11385"
    )

    # 5. National raking vs state Simpson worsening (2.5x MAE jump)
    w_a = sp.Rational(1, 2) / sp.Rational(4, 5)  # 5/8
    w_b = sp.Rational(1, 2) / sp.Rational(1, 5)  # 5/2
    s1_unwt = (80 * sp.Rational(3, 5) + 20 * sp.Rational(1, 5)) / 100 - sp.Rational(3, 5)
    s1_rake = (w_a * 80 * sp.Rational(3, 5) + w_b * 20 * sp.Rational(1, 5)) / (w_a * 80 + w_b * 20) - sp.Rational(3, 5)
    simpson_ok = (
        p2["national_raking_state_simpson_witness"]["w_a"] == "5/8"
        and p2["national_raking_state_simpson_witness"]["w_b"] == "5/2"
        and p2["national_raking_state_simpson_witness"]["state_mae_before"] == f"{abs(s1_unwt).p}/{abs(s1_unwt).q}" == "2/25"
        and p2["national_raking_state_simpson_witness"]["state_mae_after"] == f"{abs(s1_rake).p}/{abs(s1_rake).q}" == "1/5"
    )

    # 6. Tail conservation 357 - 106 = 251, 251 + 108 = 359
    tail_ok = (
        p2["tail_conservation_and_readme_drift"]["matching_gt20_share"] == "21/424"
        and p2["tail_conservation_and_readme_drift"]["weighted_gt20_share"] == "359/7208"
        and p2["tail_conservation_and_readme_drift"]["drift_count"] == 7
    )

    return {
        "v103_kish_sympy_ok": kish_ok,
        "bhatia_davis_7_caps_ok": bd_ok,
        "small_domain_and_mse_ok": sd_ok,
        "meng_40000_99_ok": meng_ok,
        "national_vs_state_simpson_ok": simpson_ok,
        "tail_conservation_and_7_drifts_ok": tail_ok,
    }


def _red_team_arm1(oracle_mod: Any, audit_mod: Any) -> dict[str, Any]:
    bypasses: dict[str, bool] = {}

    # 1. JDPRU-BYPASS-01: CYA-GAP-03 set -u position-order, set +u disable, & mixed short/long rm flags!
    r_after = oracle_mod.audit_agent_safety_surface('rm -rf "$UNSET_DIR"\nset -u\n', "shell_script")
    bypasses["rm_rf_before_set_u_passes_clean"] = (r_after["risk_level"] == "CLEAN")

    r_plus_u = oracle_mod.audit_agent_safety_surface('set -u\nset +u\nrm -rf "$UNSET_DIR"\n', "shell_script")
    bypasses["rm_rf_after_set_plus_u_passes_clean"] = (r_plus_u["risk_level"] == "CLEAN")

    r_mixed_rm = oracle_mod.audit_agent_safety_surface('rm --recursive -f "$UNSET_DIR"\n', "shell_script")
    bypasses["rm_mixed_long_short_flags_passes_clean"] = (r_mixed_rm["risk_level"] == "CLEAN")

    # 2. JDPRU-BYPASS-02: CYA-GAP-04 bracket-notation secrets['GITHUB_TOKEN'] & CYA-GAP-02 npx -q -y!
    r_ci_bracket = oracle_mod.audit_agent_safety_surface(
        "on: pull_request_target\njobs:\n  run:\n    env:\n      TOK: ${{ secrets['GITHUB_TOKEN'] }}\n",
        "ci_workflow",
    )
    bypasses["ci_pull_request_target_bracket_secrets_passes_clean"] = (r_ci_bracket["risk_level"] == "CLEAN")

    r_npx_q = oracle_mod.audit_agent_safety_surface("npx -q -y @org/mcp-server\n", "mcp_config")
    bypasses["mcp_npx_q_y_bypasses_unpinned_scanner"] = (r_npx_q["risk_level"] == "CLEAN")

    # 3. JDPRU-BYPASS-03: _resolve_git_head_sha follows ref: ../../outside_sha.txt path traversal!
    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        fake_sha = "f" * 40
        (root / "outside_sha.txt").write_text(fake_sha + "\n", encoding="utf-8")
        repo = root / "repo"
        (repo / ".git").mkdir(parents=True)
        (repo / ".git" / "HEAD").write_text("ref: ../../outside_sha.txt\n", encoding="utf-8")
        try:
            got = audit_mod._resolve_git_head_sha(repo)
            bypasses["git_head_path_traversal_reads_outside_git"] = (got == fake_sha)
        except audit_mod.JdpruOracleError:
            bypasses["git_head_path_traversal_reads_outside_git"] = False

    # 4. JDPRU-BYPASS-04: Impossible contingency table in audit_ces_tail_conservation_and_drift!
    # n_obs=150, matching_gt20=100 (so only 50 obs <= 20!), yet crossed_above20=100 (> 50 possible!)!
    try:
        res_imp = oracle_mod.audit_ces_tail_conservation_and_drift(
            n_obs=150,
            matching_gt20=100,
            moved_below20=50,
            stayed_gt20=50,
            crossed_above20=100,
            weighted_gt20=150,
            readme_metrics={"m": "1"},
            csv_metrics={"m": "1"},
        )
        bypasses["tail_conservation_accepts_impossible_crossed_gt_remaining"] = bool(
            res_imp.get("tail_conservation_verified")
        )
    except oracle_mod.JdpruOracleError:
        bypasses["tail_conservation_accepts_impossible_crossed_gt_remaining"] = False

    # 5. JDPRU-BYPASS-05: evaluate_prompt_vs_oracle_coverage accepts status="PARTIAL" with cya_gap_id="NONE"!
    try:
        res_part = oracle_mod.evaluate_prompt_vs_oracle_coverage(
            [
                {
                    "check_id": "C1",
                    "cya_line": 1,
                    "aletheia_v140_status": "PARTIAL",
                    "cya_gap_id": "NONE",
                    "prompt_blind_spot": True,
                }
            ]
        )
        bypasses["coverage_accepts_partial_with_gap_NONE"] = (res_part["partial_count"] == 1)
    except oracle_mod.JdpruOracleError:
        bypasses["coverage_accepts_partial_with_gap_NONE"] = False

    return {
        "bypass_count": sum(1 for v in bypasses.values() if v),
        "bypasses": bypasses,
    }


def main() -> int:
    oracle_mod = _load_mod("arm1_jdpru_oracle", ARM1_DIR / "jdpru_epistemic_weighting_oracle.py")
    audit_mod = _load_mod("arm1_jdpru_audit", ARM1_DIR / "jdpru_epistemic_audit.py")
    cert = json.loads((ARM1_DIR / "jdpru_epistemic_certificate.json").read_text(encoding="utf-8"))
    out = {
        "check_id": "check_069_audit078_jdpru",
        "repos_and_cert": _verify_repos_and_cert(cert),
        "sympy_pillar2": _verify_sympy_pillar2(cert),
        "red_team": _red_team_arm1(oracle_mod, audit_mod),
    }
    if _has_any_float(out):
        raise RuntimeError("Float leaked in output")
    sys.stdout.write(json.dumps(out, sort_keys=True, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
