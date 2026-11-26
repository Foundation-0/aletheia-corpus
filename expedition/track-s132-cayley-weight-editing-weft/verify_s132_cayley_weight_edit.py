#!/usr/bin/env python3
"""Pure-stdlib fail-closed verifier for Track S132 (EXP-Q26d / H18d) receipts & Weft 16 B rollback.

Zero third-party dependencies, zero bare `assert`s, zero unseeded RNG, 3-mode `-I` parity.
Enforces:
  1. Source SHA-256 binding (`source_sha256 == sha256(s132_cayley_weight_edit_weft.py)`).
  2. MLOS Zone-B hardware receipt integrity (`clean_hardware_run == True`, `anomalies == []`,
     `exit_code == 0`, canonical `receipt_sha256` recomputation, and cross-binding
     `results["mlos_zone_b_receipt_sha256"] == zb["receipt_sha256"]`).
  3. Canonical `result_sha256` self-hash integrity & duplicate-JSON-key rejection.
  4. Owner Energy Policy compliance (zero laptop `mJ/tok` or `W` keys in results).
  5. Exact `Weft` `16 B` Pi_{t0} `<4f` unit-spinor (`UNIT_SPINOR_N2_TOL = 1/1024`) &
     check-before-assign SHA-256 rollback atomicity.
  6. Independent recomputation of seed-level paired Student-t (`df=2`), Holm-Bonferroni
     `p_Holm`, `KL` reduction ratios, and literal `G1` / `G2` / `G3` / `verdict` gates.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import struct
import sys
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple


WEFT_PI_T0_BYTES = 16
UNIT_SPINOR_N2_TOL = 0.0009765625  # Exact dyadic 1/1024
KL_GATE_MAX_NATS = 0.005
SHELL_NORM_MAX_ERR = 1e-5
STAT_TOL = 0.0009765625  # Exact dyadic 1/1024
FORBIDDEN_ENERGY_SUBSTRINGS: Tuple[str, ...] = ("mj_per_tok", "mj/tok", "watts", "energy_mj")


class S132VerifyError(Exception):
    """Typed fail-closed error for Track S132 verification."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S132VerifyError(code, message)


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False, ensure_ascii=True).encode("utf-8")


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def file_sha256(path: Path) -> str:
    require_ok(path.is_file(), "FILE_MISSING", f"Missing file: {path}")
    return sha256_hex(path.read_bytes())


def _no_dup_pairs(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for k, v in pairs:
        require_ok(k not in out, "JSON_DUP_KEY", f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def load_strict_json(path: Path) -> Dict[str, Any]:
    require_ok(path.is_file(), "JSON_MISSING", f"Missing JSON file: {path}")
    try:
        raw = path.read_text(encoding="utf-8")
        obj = json.loads(raw, object_pairs_hook=_no_dup_pairs)
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise S132VerifyError("JSON_PARSE_FAIL", f"Failed to parse {path}: {exc}") from exc
    require_ok(isinstance(obj, dict), "JSON_NOT_OBJ", "Root JSON must be an object")
    return obj


def _strict_int(val: Any, code: str, name: str) -> int:
    require_ok(isinstance(val, int) and not isinstance(val, bool), code, f"{name} must be strict int")
    return val


def _strict_float(val: Any, code: str, name: str) -> float:
    require_ok(
        isinstance(val, (int, float)) and not isinstance(val, bool) and math.isfinite(float(val)),
        code,
        f"{name} must be finite real",
    )
    return float(val)


def _strict_hex64(val: Any, code: str, name: str) -> str:
    require_ok(isinstance(val, str) and len(val) == 64, code, f"{name} must be 64-char hex")
    for ch in val:
        require_ok(ch in "0123456789abcdef", code, f"{name} must be lowercase hex")
    return val


def verify_pi16_hex(hex_str: Any) -> Tuple[float, float, float, float]:
    """Validate a 16-byte (32-hex) Weft Pi_{t0} <4f unit spinor checkpoint."""
    require_ok(isinstance(hex_str, str) and len(hex_str) == 32, "PI16_HEX_LEN", "pi16 hex must be 32 chars")
    try:
        raw = bytes.fromhex(hex_str)
    except ValueError as exc:
        raise S132VerifyError("PI16_HEX_BAD", f"invalid hex: {exc}") from exc
    require_ok(len(raw) == WEFT_PI_T0_BYTES, "PI16_LEN_BAD", "pi16 must decode to 16 bytes")
    qw, qx, qy, qz = struct.unpack("<4f", raw)
    require_ok(
        math.isfinite(qw) and math.isfinite(qx) and math.isfinite(qy) and math.isfinite(qz),
        "PI16_NONFINITE",
        "pi16 contains non-finite float",
    )
    n2 = qw * qw + qx * qx + qy * qy + qz * qz
    require_ok(abs(n2 - 1.0) <= UNIT_SPINOR_N2_TOL, "PI16_NOT_UNIT", f"spinor n2={n2}")
    return (qw, qx, qy, qz)


def paired_t_df2(xs: Sequence[float], ys: Sequence[float]) -> Dict[str, float]:
    """Exact two-sided paired Student-t test for 3 seeds (df=2)."""
    require_ok(len(xs) == 3 and len(ys) == 3, "STATS_DF2_LEN", "Expected exactly 3 seeds")
    diffs = [_strict_float(a, "STATS_VAL", "x") - _strict_float(b, "STATS_VAL", "y") for a, b in zip(xs, ys)]
    mean_d = sum(diffs) / 3.0
    var_d = sum((d - mean_d) ** 2 for d in diffs) / 2.0
    if var_d <= 0.0:
        p_raw = 1.0 if mean_d == 0.0 else 0.0
        return {"mean_diff": mean_d, "p_raw": p_raw}
    se_d = math.sqrt(var_d / 3.0)
    t_stat = mean_d / se_d
    p_raw = 1.0 - abs(t_stat) / math.sqrt(2.0 + t_stat * t_stat)
    return {"mean_diff": mean_d, "p_raw": max(0.0, min(1.0, p_raw))}


def holm_3(p_vals: Sequence[float]) -> List[float]:
    require_ok(len(p_vals) == 3, "HOLM_LEN", "Expected 3 p-values")
    indexed = sorted(enumerate(p_vals), key=lambda kv: kv[1])
    out = [0.0, 0.0, 0.0]
    run_max = 0.0
    for rank, (idx, pv) in enumerate(indexed):
        adj = min(1.0, pv * float(3 - rank))
        if adj > run_max:
            run_max = adj
        out[idx] = run_max
    return out


def _scan_forbidden_energy_keys(obj: Any) -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            kl = k.lower()
            for bad in FORBIDDEN_ENERGY_SUBSTRINGS:
                require_ok(bad not in kl, "ENERGY_POLICY_VIOLATION", f"Forbidden laptop energy key: {k!r}")
            _scan_forbidden_energy_keys(v)
    elif isinstance(obj, list):
        for item in obj:
            _scan_forbidden_energy_keys(item)


def verify_zone_b_receipt(zb_path: Path) -> str:
    """Verify MLOS Zone-B hardware receipt and return its verified receipt_sha256."""
    zb = load_strict_json(zb_path)
    claimed_sha = _strict_hex64(zb.get("receipt_sha256"), "ZB_SHA_BAD", "receipt_sha256")
    body = {k: v for k, v in zb.items() if k != "receipt_sha256"}
    recomputed = sha256_hex(canonical_json_bytes(body))
    require_ok(recomputed == claimed_sha, "ZB_SHA_MISMATCH", f"Zone-B sha mismatch: {recomputed} != {claimed_sha}")
    require_ok(zb.get("clean_hardware_run") is True, "ZB_NOT_CLEAN", "clean_hardware_run must be True")
    anomalies = zb.get("anomalies")
    require_ok(isinstance(anomalies, list) and len(anomalies) == 0, "ZB_ANOMALIES", "anomalies must be empty")
    exe = zb.get("execution")
    require_ok(isinstance(exe, dict) and _strict_int(exe.get("exit_code"), "ZB_EXIT", "exit_code") == 0, "ZB_EXIT_NONZERO", "exit_code must be 0")
    require_ok(zb.get("determinism_zone") == "B", "ZB_ZONE_BAD", "determinism_zone must be 'B'")
    return claimed_sha


def bind_zone_b_into_results(results_path: Path, zb_path: Path) -> Dict[str, Any]:
    """Bind verified Zone-B receipt SHA-256 into results JSON while preserving raw run hash."""
    zb_sha = verify_zone_b_receipt(zb_path)
    res = load_strict_json(results_path)
    raw_claimed = _strict_hex64(res.get("result_sha256"), "RES_SHA_BAD", "result_sha256")
    raw_body = {k: v for k, v in res.items() if k != "result_sha256"}
    require_ok(sha256_hex(canonical_json_bytes(raw_body)) == raw_claimed, "RAW_SHA_MISMATCH", "raw result_sha256 invalid")
    if "raw_run_result_sha256" not in raw_body:
        raw_body["raw_run_result_sha256"] = raw_claimed
    raw_body["mlos_zone_b_receipt_file"] = zb_path.name
    raw_body["mlos_zone_b_receipt_sha256"] = zb_sha
    bound_sha = sha256_hex(canonical_json_bytes(raw_body))
    raw_body["result_sha256"] = bound_sha
    results_path.write_text(json.dumps(raw_body, sort_keys=True, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    return {"raw_run_result_sha256": raw_body["raw_run_result_sha256"], "mlos_zone_b_receipt_sha256": zb_sha, "result_sha256": bound_sha}


def verify_s132_bundle(track_dir: Path) -> Dict[str, Any]:
    """Full fail-closed verification of Track S132 source, Zone-B receipt, results, and gates."""
    res_path = track_dir / "s132_cayley_weight_edit_results.json"
    zb_path = track_dir / "mlos_zone_b_s132_cayley_weight_edit.json"
    src_path = track_dir / "s132_cayley_weight_edit_weft.py"

    zb_sha = verify_zone_b_receipt(zb_path)
    res = load_strict_json(res_path)
    _scan_forbidden_energy_keys(res)

    require_ok(res.get("schema") == "s132_cayley_weight_edit_results_v1", "SCHEMA_BAD", "unexpected schema")
    require_ok(
        res.get("energy_telemetry_policy") == "source_binding_and_functional_determinism_only_no_laptop_energy_claims",
        "ENERGY_POLICY_BAD",
        "missing standing energy telemetry scope policy",
    )

    # 1. Self-hash & cross-binding checks
    claimed_res_sha = _strict_hex64(res.get("result_sha256"), "RES_SHA_BAD", "result_sha256")
    res_body = {k: v for k, v in res.items() if k != "result_sha256"}
    recomp_res_sha = sha256_hex(canonical_json_bytes(res_body))
    require_ok(recomp_res_sha == claimed_res_sha, "RES_SHA_MISMATCH", "result_sha256 mismatch")

    claimed_src_sha = _strict_hex64(res.get("source_sha256"), "SRC_SHA_BAD", "source_sha256")
    actual_src_sha = file_sha256(src_path)
    require_ok(actual_src_sha == claimed_src_sha, "SRC_SHA_MISMATCH", "source_sha256 does not match runner script")

    bound_zb_sha = _strict_hex64(res.get("mlos_zone_b_receipt_sha256"), "BOUND_ZB_BAD", "mlos_zone_b_receipt_sha256")
    require_ok(bound_zb_sha == zb_sha, "BOUND_ZB_MISMATCH", "bound Zone-B receipt sha mismatch")

    # 2. Frozen specialist editor & CS-08 parity
    ed = res.get("frozen_specialist_editor")
    require_ok(
        isinstance(ed, dict)
        and ed.get("editor_sha256_invariant") is True
        and _strict_hex64(ed.get("editor_sha256_init"), "ED_SHA", "init")
        == _strict_hex64(ed.get("editor_sha256_final"), "ED_SHA", "final"),
        "EDITOR_INVARIANT_FAIL",
        "frozen specialist editor invariance failed",
    )
    cs08 = res.get("cs08_budget")
    require_ok(
        isinstance(cs08, dict)
        and cs08.get("cs08_pass") is True
        and _strict_float(cs08.get("max_param_delta_pct"), "CS08_DELTA", "max_param_delta_pct") == 0.0,
        "CS08_FAIL",
        "CS-08 exact parameter parity failed",
    )

    # 3. Per-seed independent recomputation + Pi16 spinor & poison rollback checks
    per_seed = res.get("per_seed")
    require_ok(isinstance(per_seed, list) and len(per_seed) == 3, "SEEDS_LEN", "Expected exactly 3 seed records")
    kl_a: List[float] = []
    kl_d: List[float] = []
    hold_a: List[float] = []
    hold_d: List[float] = []
    hold_base: List[float] = []
    commits_d: List[int] = []
    b0_d: List[float] = []
    max_cayley_shell = 0.0
    poison_total = 0
    poison_blocked = 0
    max_rb_drift = 0.0

    for row in per_seed:
        require_ok(isinstance(row, dict), "SEED_ROW_BAD", "seed row must be dict")
        arms = row.get("arms")
        require_ok(isinstance(arms, dict), "ARMS_BAD", "arms must be dict")
        arm_a = arms.get("Arm_A_Naive_Additive_DeltaW")
        arm_c = arms.get("Arm_C_Cayley_Tangent_Unprojected")
        arm_d = arms.get("Arm_D_Cayley_FlowNull_Weft16B")
        require_ok(
            isinstance(arm_a, dict) and isinstance(arm_c, dict) and isinstance(arm_d, dict),
            "ARMS_MISSING",
            "missing required arm records",
        )
        verify_pi16_hex(arm_d.get("final_pi16_hex"))
        kl_a.append(_strict_float(arm_a.get("final_prose_kl_nats"), "KL_A", "kl_a"))
        kl_d.append(_strict_float(arm_d.get("final_prose_kl_nats"), "KL_D", "kl_d"))
        hold_a.append(_strict_float(arm_a.get("holdout_mean_pct"), "HOLD_A", "hold_a"))
        hold_d.append(_strict_float(arm_d.get("holdout_mean_pct"), "HOLD_D", "hold_d"))
        hold_base.append(_strict_float(row.get("base_holdout_mean_pct"), "HOLD_BASE", "hold_base"))
        commits_d.append(_strict_int(arm_d.get("commits"), "COMMITS_D", "commits_d"))
        b0_d.append(_strict_float(arm_d.get("final_b0_retention_pct"), "B0_D", "b0_d"))
        max_cayley_shell = max(
            max_cayley_shell,
            _strict_float(arm_c.get("max_shell_norm_err"), "SHELL_C", "shell_c"),
            _strict_float(arm_d.get("max_shell_norm_err"), "SHELL_D", "shell_d"),
        )
        pa = arm_d.get("poison_rollback_audit")
        require_ok(isinstance(pa, dict), "POISON_MISSING", "missing poison_rollback_audit")
        poison_total += _strict_int(pa.get("attacks_total"), "POISON_TOT", "attacks_total")
        poison_blocked += _strict_int(pa.get("attacks_blocked"), "POISON_BLK", "attacks_blocked")
        require_ok(pa.get("all_weights_sha_exact") is True, "POISON_SHA", "rollback weight sha must be exact")
        for drift_key in ("max_param_rollback_drift", "max_logit_rollback_drift", "max_spinor_rollback_drift"):
            max_rb_drift = max(max_rb_drift, _strict_float(pa.get(drift_key), "RB_DRIFT", drift_key))
        for v_key in ("max_valid_rollback_param_drift", "max_valid_rollback_logit_drift", "max_valid_rollback_spinor_drift"):
            max_rb_drift = max(max_rb_drift, _strict_float(arm_d.get(v_key), "RB_VDRIFT", v_key))

    # 4. Recompute paired-t, Holm p_Holm, and literal G1/G2/G3 verdicts independently
    t_logkl = paired_t_df2([math.log(max(1e-12, v)) for v in kl_a], [math.log(max(1e-12, v)) for v in kl_d])
    t_hold_base = paired_t_df2(hold_d, hold_base)
    t_hold_a = paired_t_df2(hold_d, hold_a)
    p_holm_logkl, p_holm_base, p_holm_a = holm_3([t_logkl["p_raw"], t_hold_base["p_raw"], t_hold_a["p_raw"]])

    mean_kl_a = sum(kl_a) / 3.0
    mean_kl_d = sum(kl_d) / 3.0
    kl_ratio = mean_kl_a / max(1e-12, mean_kl_d)
    mean_hold_a = sum(hold_a) / 3.0
    mean_hold_d = sum(hold_d) / 3.0
    mean_gain_base = (sum(hold_d) - sum(hold_base)) / 3.0

    recomp_g1 = (kl_ratio >= 2.0) and (mean_hold_d >= mean_hold_a - 1.0) and (p_holm_logkl < 0.01)
    recomp_g2 = (min(commits_d) >= 4) and (mean_gain_base >= 5.0) and (p_holm_base < 0.01) and (min(b0_d) == 100.0)
    recomp_g3 = (max_cayley_shell < SHELL_NORM_MAX_ERR) and (poison_blocked == poison_total) and (poison_total > 0) and (max_rb_drift == 0.0)

    if recomp_g1 and recomp_g2 and recomp_g3:
        recomp_verdict = "CONFIRMED"
    elif recomp_g3 and (recomp_g1 or recomp_g2):
        recomp_verdict = "PARTIAL"
    else:
        recomp_verdict = "FALSIFIED"

    gates = res.get("gates")
    require_ok(isinstance(gates, dict), "GATES_MISSING", "gates dict missing")
    require_ok(gates.get("G1_prose_kl_cure") is recomp_g1, "G1_MISMATCH", "G1 verdict mismatch")
    require_ok(gates.get("G2_reserve_commits_and_holdout_gain") is recomp_g2, "G2_MISMATCH", "G2 verdict mismatch")
    require_ok(gates.get("G3_shell_norm_and_weft16b_rollback") is recomp_g3, "G3_MISMATCH", "G3 verdict mismatch")
    require_ok(gates.get("verdict") == recomp_verdict, "VERDICT_MISMATCH", "overall verdict mismatch")

    stats = res.get("stats_paired_t_df2")
    require_ok(isinstance(stats, dict), "STATS_MISSING", "stats_paired_t_df2 missing")
    require_ok(
        abs(_strict_float(stats["G1_logKL_A_minus_D"]["p_holm"], "PH1", "p_holm") - p_holm_logkl) <= STAT_TOL,
        "PHOLM_G1_MISMATCH",
        "G1 p_holm mismatch",
    )
    require_ok(
        abs(_strict_float(stats["G2_holdout_D_minus_Base"]["p_holm"], "PH2", "p_holm") - p_holm_base) <= STAT_TOL,
        "PHOLM_G2_MISMATCH",
        "G2 p_holm mismatch",
    )
    require_ok(
        abs(_strict_float(stats["G2_holdout_D_minus_A"]["p_holm"], "PH3", "p_holm") - p_holm_a) <= STAT_TOL,
        "PHOLM_G2A_MISMATCH",
        "G2_A p_holm mismatch",
    )

    summary = {
        "schema": "s132_verify_summary_v1",
        "status": "PASS",
        "verdict": recomp_verdict,
        "G1_prose_kl_cure": recomp_g1,
        "G2_reserve_commits_and_holdout_gain": recomp_g2,
        "G3_shell_norm_and_weft16b_rollback": recomp_g3,
        "kl_ratio_a_over_d": round(kl_ratio, 4),
        "mean_holdout_gain_vs_base_pp": round(mean_gain_base, 4),
        "p_holm_g1": round(p_holm_logkl, 8),
        "p_holm_g2": round(p_holm_base, 8),
        "max_cayley_shell_norm_err": max_cayley_shell,
        "poison_blocked": poison_blocked,
        "poison_total": poison_total,
        "max_rollback_drift": max_rb_drift,
        "source_sha256": actual_src_sha,
        "mlos_zone_b_receipt_sha256": zb_sha,
        "result_sha256": claimed_res_sha,
    }
    summary["summary_sha256"] = sha256_hex(canonical_json_bytes(summary))
    return summary


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Fail-closed verifier for Track S132 receipts")
    parser.add_argument("--track-dir", default=str(Path(__file__).resolve().parent))
    parser.add_argument("--bind-zone-b", action="store_true")
    args = parser.parse_args(argv)
    tdir = Path(args.track_dir)
    if args.bind_zone_b:
        info = bind_zone_b_into_results(
            tdir / "s132_cayley_weight_edit_results.json",
            tdir / "mlos_zone_b_s132_cayley_weight_edit.json",
        )
        sys.stdout.write(json.dumps(info, sort_keys=True, indent=2, allow_nan=False) + "\n")
        return 0
    out = verify_s132_bundle(tdir)
    sys.stdout.write(json.dumps(out, sort_keys=True, indent=2, allow_nan=False) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
