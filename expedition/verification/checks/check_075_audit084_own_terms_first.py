"""Independent zero-shared-code SymPy + git/portal + adversarial verifier for AUDIT-084 (OWN_TERMS_FIRST).

Verifies symbiosis/round10/arm1-own-terms-first/ independently using SymPy exact
arithmetic/orthogonal projection, direct read-only inspection of all 7 Round-10 portals
and aletheia-live @ aa471867, and adversarial red-teaming of own_terms_first_oracle.py
and own_terms_first_audit.py.

Zero floats in emitted JSON. Zero bare asserts. Deterministic across -B / -O -B / -B -W error.
Strictly read-only on all external/staged artifacts.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import Any

import sympy as sp

EXPEDITION_ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
ROUND10_ROOT = EXPEDITION_ROOT / "symbiosis" / "round10"
ARM1_DIR = ROUND10_ROOT / "arm1-own-terms-first"
PORTALS_DIR = ROUND10_ROOT / "portals"
ALETHEIA_LIVE = ROUND10_ROOT / "repos" / "aletheia-live"

if str(ARM1_DIR) not in sys.path:
    sys.path.insert(0, str(ARM1_DIR))

import own_terms_first_audit as audit_mod  # noqa: E402
import own_terms_first_oracle as oracle_mod  # noqa: E402


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CHECK_075_ASSERTION_FAILED: {msg}")


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _rat_str(val: sp.Rational) -> str:
    r = sp.Rational(val)
    return f"{int(r.p)}/{int(r.q)}"


def _check_no_floats(obj: Any, path: str = "root") -> None:
    if isinstance(obj, float):
        raise RuntimeError(f"FLOAT_DETECTED at {path}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            _check_no_floats(k, f"{path}.<key>")
            _check_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            _check_no_floats(item, f"{path}[{idx}]")


def verify_portals_and_live_calculus() -> dict[str, Any]:
    expected_shas = {
        "aletheia/pr_9_files/spec/proposals/OWN_TERMS_FIRST.md": "bd14863344c494f1e0399d486267231fe3002fe7e005d354e2f82a8c105d6746",
        "continuum/pr_1_files/continuum.md": "516f6080563f223a4d8da437d37aaff479988f08f9079bfa48116cbb4fdc3150",
        "continuum/pr_1_files/session_raw_verbatim_export.json": "0278e1396aebbe6f3fd639577c4c72f72a24215fe4d6ae4ae6fe48fa9b6eb63f",
        "cave-expedition/pr_7_files/verification/outside/symbology-and-raw-data-map/README.md": "a9863b2f6a3c36dd334c8415a4aef1eadba738b1a2b6ae5e500798217125158d",
        "cave-expedition/pr_7_files/verification/outside/symbology-and-raw-data-map/GLYPHS.md": "b112563946cac915ea261c9e5b441eaed1bde8e89748925d6910b36771eb40e2",
        "cave-expedition/pr_7_files/verification/outside/symbology-and-raw-data-map/EVIDENCE.md": "a2e067bb8c69cb3ae57d1510d6baadfc157b15ebede620e899a18f2249e27a6f",
        "cave-expedition/pr_7_files/verification/outside/symbology-and-raw-data-map/SEARCHES.md": "4d37b20c76a53ce881fdd005de4561176b62d7f0400a5caf354bc4816b6dbf35",
    }
    for rel, exp in expected_shas.items():
        fp = PORTALS_DIR / rel
        _req(fp.is_file(), f"missing portal {rel}")
        got = _sha256_file(fp)
        _req(got == exp, f"SHA mismatch for {rel}: {got} != {exp}")

    # Verify session_raw_verbatim_export.json turns 18 & 20 independently
    export_obj = json.loads(
        (PORTALS_DIR / "continuum/pr_1_files/session_raw_verbatim_export.json").read_text(encoding="utf-8")
    )
    turns = export_obj["turns"]
    t18 = turns[17]
    t20 = turns[19]
    _req(t18.get("turn") == 18 and t18.get("role") == "model", f"turn 18 mismatch: {t18.get('turn')}/{t18.get('role')}")
    _req(t20.get("turn") == 20 and t20.get("role") == "model", f"turn 20 mismatch: {t20.get('turn')}/{t20.get('role')}")
    _req("GPS-1126259462" in json.dumps(t18), "turn 18 missing GWOSC GPS-1126259462")
    _req("EPIC-200164267" in json.dumps(t20), "turn 20 missing MAST EPIC-200164267")

    # Verify live aa471867:aletheia/calculus.py independently
    commit = "aa471867b21a0645c3290dea55c46b9732765ae9"
    proc = subprocess.run(
        ["git", "-C", str(ALETHEIA_LIVE), "show", f"{commit}:aletheia/calculus.py"],
        capture_output=True,
        text=True,
        check=False,
    )
    _req(proc.returncode == 0, "git show calculus.py failed")
    calc_lines = proc.stdout.splitlines()
    _req(len(calc_lines) == 2079, f"calculus.py lines {len(calc_lines)} != 2079")
    file_io_hits = len(re.findall(r"(?:open\(|read_text|read_bytes|\bcsv\b|json\.load|np\.load)", proc.stdout))
    _req(file_io_hits == 0, f"expected 0 file I/O hits, got {file_io_hits}")
    probes = re.findall(r"^def (run_probe_c[1-6]_[a-zA-Z0-9_]+)", proc.stdout, re.MULTILINE)
    _req(len(probes) == 6, f"expected 6 composition probes, got {len(probes)}")

    # Verify key GLYPHS.md line anchors in calculus.py directly (1-indexed)
    line_checks = [
        (76, "227540"),
        (133, "exact_semantics"),
        (762, "OP-01"),
        (160, "exact_semantics"),
        (781, "OP-02"),
        (188, "exact_semantics"),
        (800, "OP-03"),
        (216, "exact_semantics"),
        (827, "OP-04"),
        (243, "exact_semantics"),
        (875, "OP-05"),
        (270, "exact_semantics"),
        (898, "OP-06"),
        (297, "exact_semantics"),
        (904, "OP-07"),
        (325, "exact_semantics"),
        (919, "OP-08"),
        (961, "def tokenize"),
        (1023, "class Parser"),
        (1236, "def eval_expr"),
    ]
    for lineno, needle in line_checks:
        _req(needle in calc_lines[lineno - 1], f"calculus.py:{lineno} missing {needle!r}; got {calc_lines[lineno - 1]!r}")

    # Verify live vs disk vs standalone cert
    cert_disk = json.loads((ARM1_DIR / "own_terms_first_certificate.json").read_text(encoding="utf-8"))
    _check_no_floats(cert_disk, "cert_disk")
    cert_live = audit_mod.run_audit(standalone=False, round10_root=ROUND10_ROOT)
    cert_standalone = audit_mod.run_audit(standalone=True)
    _check_no_floats(cert_live, "cert_live")
    _check_no_floats(cert_standalone, "cert_standalone")
    _req(cert_disk == cert_live, "cert_live diverges from disk")

    return {
        "portal_count": len(expected_shas),
        "calculus_py_lines": len(calc_lines),
        "calculus_py_file_io_hits": file_io_hits,
        "calculus_py_probes": probes,
        "glyph_line_anchors_verified": len(line_checks),
        "turns_18_20_verified_model": True,
        "live_cert_sha256": cert_live["certificate_sha256"],
        "standalone_cert_sha256": cert_standalone["certificate_sha256"],
    }


def verify_math_pillars_sympy(cert: dict[str, Any]) -> dict[str, Any]:
    """Zero-shared-code SymPy recomputation of FWER, Walsh-Hadamard ladder, & 8-glyph ratio."""
    # Pillar 1: Exact FWER & Bonferroni
    fwer_5 = sp.Rational(1) - (sp.Rational(1) - sp.Rational(1, 100)) ** 5
    fwer_10 = sp.Rational(1) - (sp.Rational(1) - sp.Rational(1, 20)) ** 10
    bonf_5 = sp.Rational(5, 100)
    bonf_10 = sp.Rational(10, 20)
    _req(fwer_5 == sp.Rational(490099501, 10000000000), f"fwer_5: {fwer_5}")
    _req(fwer_10 == sp.Rational(4108933742199, 10240000000000), f"fwer_10: {fwer_10}")

    p1 = cert["pillar1_phase1_net_invariance"]
    _req(p1["verified_invariant_witness"]["independent_fwer"] == _rat_str(fwer_5), "cert fwer_5")
    _req(p1["verified_invariant_witness"]["bonferroni_upper"] == _rat_str(bonf_5), "cert bonf_5")
    _req(p1["otf_tight01_fwer_blowup_witness"]["independent_fwer"] == _rat_str(fwer_10), "cert fwer_10")
    _req(p1["otf_tight01_fwer_blowup_witness"]["bonferroni_upper"] == _rat_str(bonf_10), "cert bonf_10")

    # Pillar 2: SymPy orthogonal matrix projection on Walsh-Hadamard length-8 basis
    w1 = sp.Matrix([1, 1, 1, 1, -1, -1, -1, -1])
    w2 = sp.Matrix([1, 1, -1, -1, 1, 1, -1, -1])
    w3 = sp.Matrix([1, -1, 1, -1, 1, -1, 1, -1])
    _req(w1.dot(w2) == 0 and w1.dot(w3) == 0 and w2.dot(w3) == 0, "Walsh vectors not orthogonal")

    y2 = 4 * w1 + 2 * w2
    y3 = 4 * w1 + 2 * w2 + 2 * w3
    _req(y2.dot(y2) == 160 and y3.dot(y3) == 192, "energies mismatch")

    def _proj_ratios(y: sp.Matrix) -> tuple[sp.Rational, sp.Rational]:
        p_1 = (y.dot(w1) / w1.dot(w1)) * w1
        p_2 = p_1 + (y.dot(w2) / w2.dot(w2)) * w2
        r1 = y - p_1
        r2 = y - p_2
        return sp.Rational(r1.dot(r1), y.dot(y)), sp.Rational(r2.dot(r2), y.dot(y))

    e2_r1, e2_r2 = _proj_ratios(y2)
    e3_r1, e3_r2 = _proj_ratios(y3)
    _req(e2_r1 == sp.Rational(1, 5) and e2_r2 == 0, f"y2 ratios: {e2_r1}, {e2_r2}")
    _req(e3_r1 == sp.Rational(1, 3) and e3_r2 == sp.Rational(1, 6), f"y3 ratios: {e3_r1}, {e3_r2}")

    p2 = cert["pillar2_continuum_remainder_ladder"]
    _req(p2["otf_tight02_finite_misspecification_confound"]["rungs"][0]["train_residual_energy_ratio"] == "1/5", "cert y2 r1")
    _req(p2["otf_tight02_finite_misspecification_confound"]["rungs"][1]["train_residual_energy_ratio"] == "0/1", "cert y2 r2")
    _req(p2["ladder_surviving_structured_remainder"]["rungs"][0]["train_residual_energy_ratio"] == "1/3", "cert y3 r1")
    _req(p2["ladder_surviving_structured_remainder"]["rungs"][1]["train_residual_energy_ratio"] == "1/6", "cert y3 r2")

    # Pillar 3: 8-glyph ratio
    p3 = cert["pillar3_honest_8_glyph_audit"]
    _req(p3["renaming_ratio"] == "7/8" and p3["renaming_pct"] == "87.50" and p3["new_primitive_ratio"] == "0/1", "cert glyphs")

    return {
        "fwer_5_exact": _rat_str(fwer_5),
        "fwer_10_exact": _rat_str(fwer_10),
        "walsh_y2_ratios": [_rat_str(e2_r1), _rat_str(e2_r2)],
        "walsh_y3_ratios": [_rat_str(e3_r1), _rat_str(e3_r2)],
        "glyph_renaming_ratio": "7/8",
    }


def run_adversarial_red_team() -> dict[str, Any]:
    """Probe own_terms_first_oracle.py for concrete soundness & falsification bypasses."""
    bypasses: list[dict[str, Any]] = []

    strict_spec = {
        "min_signal_margin": "1/2",
        "max_net_spread": "1/10",
        "max_control_score": "1/10",
        "fwer_alpha": "1/20",
        "per_test_alpha": "1/100",
        "unseen_data_verified": True,
        "input_sha256_pinned": True,
        "measurable_definition_present": True,
    }
    axes = ("sampling_rate", "quantisation", "amplitude_scale", "window", "instrument")

    # Probe 1 (OTF-BUG-01 [HIGH]): IEEE-754 float silently accepted when measurable_definition_present=False
    try:
        r1 = oracle_mod.audit_phase1_net_invariance_gate(
            net_measurements=[0.75],
            pinned_spec=dict(strict_spec, measurable_definition_present=False),
        )
        bypasses.append(
            {
                "id": "OTF-BUG-01",
                "severity": "HIGH",
                "target": "own_terms_first_oracle.audit_phase1_net_invariance_gate (L199-210)",
                "detail": "Silently accepts raw IEEE-754 float in net_measurements when measurable_definition_present=False, violating Falsification Criterion #2.",
                "observed": r1,
            }
        )
    except oracle_mod.OtfOracleError as exc:
        if exc.code != "FLOAT_FORBIDDEN":
            bypasses.append(
                {
                    "id": "OTF-BUG-01-wrong-code",
                    "severity": "MED",
                    "target": "own_terms_first_oracle.audit_phase1_net_invariance_gate",
                    "detail": f"Expected FLOAT_FORBIDDEN, got {exc.code}",
                }
            )

    # Probe 2a (OTF-BUG-02a [HIGH]): Zero signal with negative nulls certified as P1_VERIFIED_INVARIANT
    zero_sig_nets = [
        {"axis": ax, "net_id": f"Z{i}", "obs_score": "0", "iid_null_score": "-1", "spec_null_score": "-1", "control_score": "1/20"}
        for i, ax in enumerate(axes, start=1)
    ]
    try:
        r2a = oracle_mod.audit_phase1_net_invariance_gate(zero_sig_nets, strict_spec)
        if r2a["phase1_verdict"] == "P1_VERIFIED_INVARIANT":
            bypasses.append(
                {
                    "id": "OTF-BUG-02a",
                    "severity": "HIGH",
                    "target": "own_terms_first_oracle.audit_phase1_net_invariance_gate (L233-270)",
                    "detail": "Zero observed signal (obs=0 < control=1/20) with negative nulls (-1) certified as P1_VERIFIED_INVARIANT.",
                    "observed": r2a,
                }
            )
    except oracle_mod.OtfOracleError:
        pass

    # Probe 2b (OTF-BUG-02b [HIGH]): Non-negative scores where negative control (1/20) is 2.5x LARGER than obs (1/50)!
    ctrl_exceeds_obs_nets = [
        {"axis": ax, "net_id": f"C{i}", "obs_score": "1/50", "iid_null_score": "0", "spec_null_score": "0", "control_score": "1/20"}
        for i, ax in enumerate(axes, start=1)
    ]
    try:
        r2b = oracle_mod.audit_phase1_net_invariance_gate(
            ctrl_exceeds_obs_nets,
            dict(strict_spec, min_signal_margin="1/100", max_control_score="1/10"),
        )
        if r2b["phase1_verdict"] == "P1_VERIFIED_INVARIANT":
            bypasses.append(
                {
                    "id": "OTF-BUG-02b",
                    "severity": "HIGH",
                    "target": "own_terms_first_oracle.audit_phase1_net_invariance_gate (L233-270)",
                    "detail": "All-nonnegative signal obs=1/50 is 2.5x SMALLER than negative control=1/20, yet certified P1_VERIFIED_INVARIANT (violates Rule 5).",
                    "observed": r2b,
                }
            )
    except oracle_mod.OtfOracleError:
        pass

    # Probe 3 (OTF-BUG-03 [HIGH]): In-model amplitude shift (1/2)*w1 inflates unseen_residual_energy_ratio from true 1/11 (<1/10) to 5/44 (>=1/10)
    w1 = [1, 1, 1, 1, -1, -1, -1, -1]
    w2 = [1, 1, -1, -1, 1, 1, -1, -1]
    w3 = [1, -1, 1, -1, 1, -1, 1, -1]
    # y_train = (5/2)*w1 + 1*w2 + 1*w3 ; y_unseen = 3*w1 + 1*w2 + 1*w3
    # True unseen orthogonal remainder outside span(w1, w2) is 1*w3 -> energy ratio = 1/11 = 9.09% < 1/10!
    y_tr_shift = [sp.Rational(5, 2) * a + b + c for a, b, c in zip(w1, w2, w3)]
    y_un_shift = [3 * a + b + c for a, b, c in zip(w1, w2, w3)]
    r3 = oracle_mod.audit_continuum_remainder_ladder_exact(
        train_signal=[_rat_str(x) for x in y_tr_shift],
        unseen_signal=[_rat_str(x) for x in y_un_shift],
        basis_vectors=[w1, w2],
        scrambled_null_corr_sq=["1/10", "1/10"],
        min_unseen_corr_sq="4/5",
        min_remainder_energy_ratio="1/10",
    )
    if r3["classification"] == "STRUCTURED_REMAINDER_SURVIVING_LADDER":
        bypasses.append(
            {
                "id": "OTF-BUG-03",
                "severity": "HIGH",
                "target": "own_terms_first_oracle.audit_continuum_remainder_ladder_exact (L366-384)",
                "detail": "In-model shift (1/2)*w1 inside span(w1,w2) pollutes r_un=y_unseen-y_hat_train, inflating unseen_residual_energy_ratio from true orthogonal 1/11 (<1/10) to 5/44 (>=1/10) and falsely certifying STRUCTURED_REMAINDER_SURVIVING_LADDER.",
                "observed_rung2": r3["rungs"][1],
                "observed_classification": r3["classification"],
            }
        )

    # Probe 4 (OTF-BUG-04 [MED]): Duplicate glyph symbol collision & case-variant ID duplicates
    dup_sym_entry = [
        {
            "op_id": "OP-01",
            "symbol": "U+29C4 schur_pushforward",
            "reproducible_from_rules": True,
            "unseen_physical_prediction": False,
            "adds_rule_beyond_standard": False,
            "overloads_distinct_constructs": False,
        },
        {
            "op_id": "OP-09",
            "symbol": "U+29C4 schur_pushforward",
            "reproducible_from_rules": True,
            "unseen_physical_prediction": False,
            "adds_rule_beyond_standard": False,
            "overloads_distinct_constructs": False,
        },
    ]
    try:
        r4a = oracle_mod.audit_symbol_utility_rule2(dup_sym_entry)
        bypasses.append(
            {
                "id": "OTF-BUG-04a",
                "severity": "MED",
                "target": "own_terms_first_oracle.audit_symbol_utility_rule2 (L433-450)",
                "detail": "Accepts two distinct op_ids sharing the exact same glyph symbol string with overloads_distinct_constructs=False.",
                "observed": r4a["counts"],
            }
        )
    except oracle_mod.OtfOracleError:
        pass

    case_dup_ops = [
        dict(dup_sym_entry[0], op_id="OP-01", symbol="U+29C4 a"),
        dict(dup_sym_entry[0], op_id="op-01", symbol="U+29C5 b"),
    ]
    try:
        r4b = oracle_mod.audit_symbol_utility_rule2(case_dup_ops)
        bypasses.append(
            {
                "id": "OTF-BUG-04b",
                "severity": "MED",
                "target": "own_terms_first_oracle.audit_symbol_utility_rule2 (L447-450)",
                "detail": "Case-variant duplicate op_id ('OP-01' vs 'op-01') accepted without DUPLICATE_ID.",
                "observed": r4b["total_symbols"],
            }
        )
    except oracle_mod.OtfOracleError:
        pass

    return {
        "bypasses_found": len(bypasses),
        "bypasses": bypasses,
    }


def run_extra_edge_probes() -> dict[str, Any]:
    """Fresh boundary probes verifying AUDIT-084R fixes across all 4 defect classes."""
    axes = ("sampling_rate", "quantisation", "amplitude_scale", "window", "instrument")
    strict_spec = {
        "min_signal_margin": "1/2",
        "max_net_spread": "1/10",
        "max_control_score": "1/10",
        "fwer_alpha": "1/20",
        "per_test_alpha": "1/100",
        "unseen_data_verified": True,
        "input_sha256_pinned": True,
        "measurable_definition_present": True,
    }

    # 1. Float inside nested dict when measurable_definition_present=False -> FLOAT_FORBIDDEN
    got_code = None
    try:
        oracle_mod.audit_phase1_net_invariance_gate(
            [{"obs": 0.5}], dict(strict_spec, measurable_definition_present=False)
        )
    except oracle_mod.OtfOracleError as exc:
        got_code = exc.code
    _req(got_code == "FLOAT_FORBIDDEN", f"nested float early-return got {got_code}")

    # 2. Negative observed signal with larger negative nulls -> NOT P1_VERIFIED_INVARIANT
    neg_sig_nets = [
        {"axis": ax, "net_id": f"NEG{i}", "obs_score": "-1/5", "iid_null_score": "-1", "spec_null_score": "-1", "control_score": "0"}
        for i, ax in enumerate(axes, start=1)
    ]
    r_neg = oracle_mod.audit_phase1_net_invariance_gate(neg_sig_nets, strict_spec)
    _req(r_neg["phase1_verdict"] != "P1_VERIFIED_INVARIANT", f"neg_sig certified: {r_neg}")

    # 3. Signal with negative control strictly exceeding obs-min_margin boundary (obs=11/20, ctrl=-1/10 -> margin 9/20 < 1/2!)
    ctrl_margin_nets = [
        {"axis": ax, "net_id": f"CM{i}", "obs_score": "11/20", "iid_null_score": "0", "spec_null_score": "0", "control_score": "-1/10"}
        for i, ax in enumerate(axes, start=1)
    ]
    r_cm = oracle_mod.audit_phase1_net_invariance_gate(ctrl_margin_nets, strict_spec)
    _req(r_cm["phase1_verdict"] == "P1_FAILED_NULL_OR_CONTROL" and "RULE5_NEGATIVE_CONTROL_CONTAMINATED" in r_cm["violation_codes"], f"ctrl_margin: {r_cm}")

    # 4. Exact boundary passing: obs=3/5, iid=-1/10 (margin 1/2), spec=1/10 (margin 1/2), ctrl=-1/10 (margin 1/2)
    exact_ok_nets = [
        {"axis": ax, "net_id": f"OK{i}", "obs_score": "3/5", "iid_null_score": "-1/10", "spec_null_score": "1/10", "control_score": "-1/10"}
        for i, ax in enumerate(axes, start=1)
    ]
    r_ok = oracle_mod.audit_phase1_net_invariance_gate(exact_ok_nets, strict_spec)
    _req(r_ok["phase1_verdict"] == "P1_VERIFIED_INVARIANT", f"exact_ok failed: {r_ok}")

    # 5. Case-variant duplicate net_id ('N1' vs 'n1') rejected with DUPLICATE_ID
    dup_net_code = None
    try:
        bad_nets = list(exact_ok_nets) + [dict(exact_ok_nets[0], net_id="ok1")]
        oracle_mod.audit_phase1_net_invariance_gate(bad_nets, strict_spec)
    except oracle_mod.OtfOracleError as exc:
        dup_net_code = exc.code
    _req(dup_net_code == "DUPLICATE_ID", f"case-dup net_id got {dup_net_code}")

    # 6. Ladder exact orthogonal unseen projection: amplitude-scaled unseen signal y_unseen = 10*w1 + 5*w2 + 4*w3
    # True orthogonal remainder is 4*w3 -> energy ratio 16/(100+25+16) = 16/141 > 1/10, corr_sq == 1/1!
    w1 = [1, 1, 1, 1, -1, -1, -1, -1]
    w2 = [1, 1, -1, -1, 1, 1, -1, -1]
    w3 = [1, -1, 1, -1, 1, -1, 1, -1]
    y_tr = [4 * a + 2 * b + 2 * c for a, b, c in zip(w1, w2, w3)]
    y_un_scaled = [10 * a + 5 * b + 4 * c for a, b, c in zip(w1, w2, w3)]
    r_sc = oracle_mod.audit_continuum_remainder_ladder_exact(
        y_tr, y_un_scaled, [w1, w2], ["1/10", "1/10"], "4/5", "1/10"
    )
    _req(
        r_sc["classification"] == "STRUCTURED_REMAINDER_SURVIVING_LADDER"
        and r_sc["rungs"][1]["unseen_residual_energy_ratio"] == "16/141"
        and r_sc["rungs"][1]["unseen_residual_corr_sq"] == "1/1",
        f"scaled orthogonal invariance failed: {r_sc}",
    )

    # 7. Case-variant duplicate symbol ('U+29C4 a' vs 'u+29c4 A') rejected with DUPLICATE_SYMBOL
    dup_sym_code = None
    try:
        oracle_mod.audit_symbol_utility_rule2(
            [
                {"op_id": "OP-01", "symbol": "U+29C4 Alpha", "reproducible_from_rules": True, "unseen_physical_prediction": False, "adds_rule_beyond_standard": False, "overloads_distinct_constructs": False},
                {"op_id": "OP-02", "symbol": "u+29c4 alpha", "reproducible_from_rules": True, "unseen_physical_prediction": False, "adds_rule_beyond_standard": False, "overloads_distinct_constructs": False},
            ]
        )
    except oracle_mod.OtfOracleError as exc:
        dup_sym_code = exc.code
    _req(dup_sym_code == "DUPLICATE_SYMBOL", f"case-dup symbol got {dup_sym_code}")

    return {"extra_probes_passed": 7}


def main() -> int:
    cert_live = audit_mod.run_audit(standalone=False, round10_root=ROUND10_ROOT)
    result = {
        "check_id": "check_075_audit084_own_terms_first",
        "portals_and_calculus": verify_portals_and_live_calculus(),
        "math_pillars_sympy": verify_math_pillars_sympy(cert_live),
        "red_team": run_adversarial_red_team(),
        "extra_edge_probes": run_extra_edge_probes(),
    }
    _check_no_floats(result, "result")
    sys.stdout.write(json.dumps(result, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
