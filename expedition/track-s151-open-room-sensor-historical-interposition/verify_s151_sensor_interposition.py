#!/usr/bin/env python3
"""Track S151 (PREREG-W20 / EXP-Q38a..c) Pure-Stdlib Fail-Closed Verifier.

Independently verifies anonymized Track S151 open-room sensor interposition
results JSON certificates with zero external dependencies (runs under
`python3 -I`, `-I -O`, and `-I -W error`):
  1. Cryptographic dual-SHA-256 integrity (`payload_sha256`, `results_sha256`).
  2. Privacy, zero-raw-media, hard-shutoff (`<= 1795693500` / `05:45:00 CST`),
     zero-SSID/MAC, zero-host-path, and zero-laptop-energy-claim enforcement.
  3. Exact pure-Z/Q recomputation of embedded historical operators:
     - Zero-log `cmp_power` Al-Farabi `53-TET` & `12-TET` peak-ratio steps (`H20-B2`),
     - Exact Haynsworth Sylvester inertia additivity (`H20-A2`) & Hermitian PSD (`H20-B3`),
     - Exact Qin/Maya rational tachometer shaft & CRT phase-sync periods (`H20-B1`),
     - Exact Panini `C1P` bitset compression ratio & Khipu zero-escape invariant (`H20-C2`).
  4. Exact Holm-Bonferroni step-down p-value recomputation & honest Law-4
     verdict re-derivation across all 7 hypotheses (`H20-A1..C2`).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import hmac
import json
import math
from pathlib import Path
import sys
from typing import Any, Dict, List, Optional, Sequence, Tuple

SCHEMA_S151_RESULTS = "aletheia.s151.open_room_interposition_results.v1"
PREREG_W20_SHA256 = "5afbdf4372186e22f89f72452f00477559e4bc69185cc05975df3b00aa66c717"
ABSOLUTE_HARD_STOP_EPOCH = 1795693500
PREREG_SHUTOFF_CEILING_EPOCH = 1795693620  # 2026-11-26 05:47:00 CST (PREREG-W20 line 5)
MAX_JSON_DEPTH = 24
STOCHASTIC_KEYS = ("H20-A1", "H20-A2", "H20-B1", "H20-B2", "H20-B3", "H20-C1")
ALL_HYP_KEYS = ("H20-A1", "H20-A2", "H20-B1", "H20-B2", "H20-B3", "H20-C1", "H20-C2")
FORBIDDEN_SUBSTRINGS = ("/" + "home" + "/", "mj/tok", "bssid", "mac_addr")


class S151VerifyError(ValueError):
    """Fail-closed verification error for Track S151."""

    def __init__(self, code: str, detail: str) -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"[{code}] {detail}")


def require_ok(cond: bool, code: str, detail: str) -> None:
    if not cond:
        raise S151VerifyError(code, detail)


def _canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(
        obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False
    ).encode("utf-8")


def _parse_frac_str(text: Any, name: str) -> Fraction:
    require_ok(type(text) is str and "/" in text, "BAD_FRAC_STR", f"{name} must be 'p/q'")
    parts = text.split("/")
    require_ok(len(parts) == 2, "BAD_FRAC_STR", f"{name} must have single '/'")
    try:
        num = int(parts[0])
        den = int(parts[1])
    except ValueError as exc:
        raise S151VerifyError("BAD_FRAC_STR", f"{name} non-int parts") from exc
    require_ok(den > 0, "BAD_FRAC_DEN", f"{name} denominator must be > 0")
    return Fraction(num, den)


def validate_json_tree_clean(root: Any, max_depth: int = MAX_JSON_DEPTH) -> None:
    """Reject NaN/Inf floats, excessive nesting, non-str keys, and leak substrings."""
    stack: List[Tuple[Any, int]] = [(root, 0)]
    while stack:
        node, depth = stack.pop()
        require_ok(depth <= max_depth, "JSON_DEPTH", "JSON nesting depth exceeded")
        t = type(node)
        if t is float:
            require_ok(math.isfinite(node), "NONFINITE_FLOAT", "NaN/Inf forbidden")
        elif t is str:
            low = node.lower()
            for bad in FORBIDDEN_SUBSTRINGS:
                require_ok(bad not in low, "FORBIDDEN_LEAK", f"Forbidden token {bad}")
        elif t is dict:
            for k, v in node.items():
                require_ok(type(k) is str, "BAD_KEY", "JSON keys must be str")
                klow = k.lower()
                for bad in FORBIDDEN_SUBSTRINGS:
                    require_ok(bad not in klow, "FORBIDDEN_LEAK", f"Forbidden key {bad}")
                stack.append((v, depth + 1))
        elif t is list:
            for item in node:
                stack.append((item, depth + 1))
        elif t in (int, bool) or node is None:
            continue
        else:
            raise S151VerifyError("BAD_JSON_TYPE", f"Unsupported type {t.__name__}")


def cmp_power(y_num: int, y_den: int, x_num: int, x_den: int, p: int, q: int) -> int:
    """Zero-log exact BigInt sign of (y_num/y_den)^q - (x_num/x_den)^p."""
    require_ok(
        y_num > 0 and y_den > 0 and x_num > 0 and x_den > 0 and q > 0,
        "BAD_CMP_POWER",
        "cmp_power requires positive rationals and q > 0",
    )
    if p >= 0:
        lhs = (y_num ** q) * (x_den ** p)
        rhs = (x_num ** p) * (y_den ** q)
    else:
        ap = -p
        lhs = (y_num ** q) * (x_num ** ap)
        rhs = (x_den ** ap) * (y_den ** q)
    if lhs > rhs:
        return 1
    if lhs < rhs:
        return -1
    return 0


def exact_nearest_tet_step_z(r: Fraction, n_tet: int) -> int:
    """Zero-log exact nearest N-TET step in 0..n_tet via pure-Z cmp_power."""
    require_ok(r > 0 and n_tet > 0, "BAD_TET_ARG", "r and n_tet must be positive")
    rr = r
    while rr >= Fraction(2, 1):
        rr = rr / Fraction(2, 1)
    while rr < Fraction(1, 1):
        rr = rr * Fraction(2, 1)
    lo, hi = 0, n_tet
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if cmp_power(rr.numerator, rr.denominator, 2, 1, mid, n_tet) >= 0:
            lo = mid
        else:
            hi = mid - 1
    k_lo = lo
    k_hi = min(n_tet, k_lo + 1)
    r2 = rr * rr
    if cmp_power(r2.numerator, r2.denominator, 2, 1, k_lo + k_hi, n_tet) >= 0:
        return k_hi
    return k_lo


def holm_bonferroni(pvals: Dict[str, float]) -> Dict[str, float]:
    """Exact Holm-Bonferroni step-down adjusted p-values."""
    items = sorted(pvals.items(), key=lambda kv: kv[1])
    m = len(items)
    adj: Dict[str, float] = {}
    running_max = 0.0
    for rank, (key, pv) in enumerate(items):
        require_ok(0.0 <= pv <= 1.0, "BAD_PVAL", f"p-value out of [0,1] for {key}")
        val = min(1.0, pv * float(m - rank))
        if val < running_max:
            val = running_max
        running_max = val
        adj[key] = round(val, 8)
    return adj


def verify_privacy_and_shutoff(rec: Any) -> None:
    """Enforce PREREG-W20 hard shutoff, zero raw media, zero handles, zero leaks."""
    require_ok(type(rec) is dict, "BAD_RECEIPT", "privacy_and_shutoff_receipt must be dict")
    hard_stop = rec.get("hard_stop_epoch_s")
    stop_ep = rec.get("stop_epoch_s")
    start_ep = rec.get("start_epoch_s")
    require_ok(
        type(hard_stop) is int and hard_stop <= ABSOLUTE_HARD_STOP_EPOCH,
        "HARD_STOP_EXCEEDED",
        "hard_stop_epoch_s exceeds 05:45:00 CST ceiling",
    )
    require_ok(
        isinstance(stop_ep, (int, float))
        and isinstance(start_ep, (int, float))
        and stop_ep >= start_ep,
        "BAD_EPOCHS",
        "stop_epoch_s must be >= start_epoch_s",
    )
    require_ok(
        stop_ep <= float(PREREG_SHUTOFF_CEILING_EPOCH),
        "PAST_HARD_STOP",
        "Collector teardown exceeded 05:47:00 CST PREREG-W20 shutoff ceiling",
    )
    require_ok(
        type(rec.get("stopped_before_hard_stop")) is bool,
        "STOP_FLAG_TYPE",
        "stopped_before_hard_stop must be bool",
    )
    require_ok(rec.get("video_handles_after_close") == 0, "LEAKED_VIDEO_HANDLE", "video_handles_after_close != 0")
    require_ok(rec.get("raw_media_files_count") == 0, "RAW_MEDIA_LEAK", "raw_media_files_count != 0")
    require_ok(rec.get("passive_zero_output_enforced") is True, "NOT_PASSIVE", "Must enforce passive capture")
    require_ok(rec.get("zero_power_energy_reads") is True, "POWER_READ_LEAK", "Must enforce zero power/energy reads")
    require_ok(rec.get("zero_ssid_mac_reads") is True, "SSID_MAC_LEAK", "Must enforce zero SSID/MAC reads")


def verify_exact_operators(hyps: Dict[str, Any]) -> None:
    """Re-verify pure-Z/Q mathematical operator witnesses embedded across H20-A2, B1, B2, B3, C2."""
    # H20-A2: Haynsworth Sylvester inertia additivity + SPD
    a2 = hyps["H20-A2"]
    if a2.get("verdict") != "INSUFFICIENT_DATA":
        in_f = a2["inertia_full_12x12"]
        in_i = a2["inertia_interior_4x4"]
        in_s = a2["inertia_schur_boundary_8x8"]
        require_ok(
            type(in_f) is list and len(in_f) == 3 and type(in_i) is list and len(in_i) == 3 and type(in_s) is list and len(in_s) == 3,
            "BAD_INERTIA_FMT",
            "H20-A2 inertias must be length-3 int lists",
        )
        require_ok(
            all(in_f[k] == in_i[k] + in_s[k] for k in range(3)) and in_f[2] == 0,
            "HAYNSWORTH_MISMATCH",
            "H20-A2 Haynsworth inertia additivity or SPD failed",
        )
        require_ok(a2.get("exact_q_haynsworth_inertia_additivity") is True, "HAYNSWORTH_FLAG", "Haynsworth flag False")

    # H20-B1: Qin/Maya exact rational tachometer shaft & CRT phase-sync periods
    b1 = hyps["H20-B1"]
    if b1.get("verdict") != "INSUFFICIENT_DATA":
        for w in b1["qin_maya_crt_beat_witnesses"]:
            r1 = w["rpm1"]
            r2 = w["rpm2"]
            require_ok(type(r1) is int and type(r2) is int and r1 > 0 and r2 > 0, "BAD_RPM", "RPM must be positive int")
            q1 = Fraction(r1, 60)
            q2 = Fraction(r2, 60)
            diff_q = abs(q1 - q2)
            g_num = math.gcd(q1.numerator, q2.numerator)
            l_den = (q1.denominator * q2.denominator) // math.gcd(q1.denominator, q2.denominator)
            sync_q = Fraction(l_den, g_num)
            require_ok(_parse_frac_str(w["f1_hz_q"], "f1_hz_q") == q1, "CRT_F1_MISMATCH", "f1_hz_q mismatch")
            require_ok(_parse_frac_str(w["f2_hz_q"], "f2_hz_q") == q2, "CRT_F2_MISMATCH", "f2_hz_q mismatch")
            require_ok(_parse_frac_str(w["beat_hz_q"], "beat_hz_q") == diff_q, "CRT_BEAT_MISMATCH", "beat_hz_q mismatch")
            require_ok(_parse_frac_str(w["crt_phase_sync_s_q"], "crt_sync") == sync_q, "CRT_SYNC_MISMATCH", "CRT sync mismatch")

    # H20-B2: Zero-log cmpPower exact 53-TET & 12-TET step check on embedded peak pairs
    b2 = hyps["H20-B2"]
    if b2.get("verdict") != "INSUFFICIENT_DATA":
        for stratum_key in ("stratum_all_peaks", "stratum_mains_excluded"):
            st = b2[stratum_key]
            for pr in st.get("sample_pairs_exact_cmpPower", []):
                rq = _parse_frac_str(pr["ratio_q"], "ratio_q")
                exp_k53 = exact_nearest_tet_step_z(rq, 53)
                exp_k12 = exact_nearest_tet_step_z(rq, 12)
                require_ok(pr["k53"] == exp_k53, "CMPPOWER_K53_MISMATCH", "k53 mismatch vs pure-Z cmpPower")
                require_ok(pr["k12"] == exp_k12, "CMPPOWER_K12_MISMATCH", "k12 mismatch vs pure-Z cmpPower")

    # H20-B3: Hermitian PSD projected inertia check (n_neg == 0)
    b3 = hyps["H20-B3"]
    if b3.get("verdict") != "INSUFFICIENT_DATA":
        ih = b3["exact_q_session_mean_fan_hermitian_inertia"]
        require_ok(type(ih) is list and len(ih) == 3 and ih[2] == 0, "HERMITIAN_NEG_EIG", "Hermitian CSD must be PSD")
        require_ok(b3["psd_violations"] == 0, "PSD_VIOLATION", "psd_violations must be 0")

    # H20-C2: Khipu escapes arithmetic & exact Panini C1P compression ratio check
    c2 = hyps["H20-C2"]
    if c2.get("verdict") != "INSUFFICIENT_DATA":
        kh = c2["khipu_tree_checksum"]
        require_ok(
            kh["tamper_trials"] - kh["tamper_detected"] == kh["tamper_escapes"],
            "KHIPU_COUNT_MISMATCH",
            "Khipu tamper arithmetic mismatch",
        )
        pm = c2["panini_c1p_live_replay"]["monotone_thermal_regimes"]
        n_sp = pm["spine_len"]
        n_tg = pm["tag_count"]
        idx_bits = max(1, (n_sp - 1).bit_length())
        exp_naive = n_tg * n_sp
        exp_c1p = n_tg * 2 * idx_bits
        exp_ratio = Fraction(exp_naive, max(1, exp_c1p))
        require_ok(pm["naive_bitset_bits"] == exp_naive, "PANINI_NAIVE_MISMATCH", "naive_bitset_bits mismatch")
        require_ok(pm["c1p_descriptor_bits"] == exp_c1p, "PANINI_C1P_MISMATCH", "c1p_descriptor_bits mismatch")
        require_ok(
            _parse_frac_str(pm["compression_ratio_q"], "compression_ratio_q") == exp_ratio,
            "PANINI_RATIO_MISMATCH",
            "Panini compression_ratio_q mismatch",
        )


def _expected_verdicts(hyps: Dict[str, Any], p_holm: Dict[str, float]) -> Dict[str, str]:
    """Re-derive Law-4 verdicts strictly from PREREG-W20 kill gates."""
    out: Dict[str, str] = {}

    a1 = hyps["H20-A1"]
    if a1["primary_stability_ratio"] >= 2.0 and p_holm["H20-A1"] < 0.01 and a1["auroc_ir_real_vs_noise"] >= 0.90:
        out["H20-A1"] = "CONFIRMED"
    elif p_holm["H20-A1"] < 0.01 and a1["auroc_ir_real_vs_noise"] >= 0.90:
        out["H20-A1"] = "PARTIAL"
    else:
        out["H20-A1"] = "FALSIFIED"

    a2 = hyps["H20-A2"]
    if a2["heldout_schur_r2"] > 0.05 and p_holm["H20-A2"] < 0.01 and a2["p_raw_spatial_null"] < 0.01:
        out["H20-A2"] = "CONFIRMED"
    elif a2["heldout_schur_r2"] > 0.05 and p_holm["H20-A2"] < 0.01:
        out["H20-A2"] = "PARTIAL"
    elif a2["interior_temporal_snr_ratio"] < 1.25 and a2["interior_mean_lag1_acorr"] < 0.25:
        out["H20-A2"] = "NULL_STATIC_ROOM"
    else:
        out["H20-A2"] = "FALSIFIED"

    if p_holm["H20-B1"] < 0.01:
        out["H20-B1"] = "CONFIRMED"
    else:
        out["H20-B1"] = "FALSIFIED"

    b2 = hyps["H20-B2"]
    st2 = b2["stratum_mains_excluded"]
    if (
        p_holm["H20-B2"] < 0.01
        and st2["mean_53tet_cents_cmpPower"] is not None
        and st2["mean_53tet_cents_cmpPower"] < st2["mean_12tet_cents_cmpPower"]
    ):
        out["H20-B2"] = "CONFIRMED"
    else:
        out["H20-B2"] = "FALSIFIED"

    b3 = hyps["H20-B3"]
    if b3["psd_violations"] == 0 and p_holm["H20-B3"] < 0.01 and b3["directional_vs_diffuse_reff_gap"] > 0.2:
        if b3["n_transients_fitted"] >= 5 and b3["p_raw_transient_damping_diff"] < 0.01:
            out["H20-B3"] = "CONFIRMED"
        else:
            out["H20-B3"] = "PARTIAL"
    else:
        out["H20-B3"] = "FALSIFIED"

    c1 = hyps["H20-C1"]
    if c1["n_pairs_surviving_both_nulls_holm_001"] >= 1 and c1["cech_h1_nonzero_holonomy_count"] >= 1:
        out["H20-C1"] = "CONFIRMED"
    elif c1["n_pairs_surviving_both_nulls_holm_001"] >= 1:
        out["H20-C1"] = "PARTIAL"
    else:
        out["H20-C1"] = "FALSIFIED"

    c2 = hyps["H20-C2"]
    khipu_ok = c2["khipu_tree_checksum"]["tamper_escapes"] == 0
    pm = c2["panini_c1p_live_replay"]["monotone_thermal_regimes"]
    panini_ok = bool(pm["c1p_admissible"]) and pm["compression_ratio_float"] > 1.0
    tg = c2["thermal_governor_live_replay"]
    reds = [
        tg[k]["reduction_ratio"]
        for k in ("operating_band_2c_deadband", "operating_band_5c_deadband", "default_70_78_85_ladder")
        if tg[k]["reduction_ratio"] is not None
    ]
    best_red = max(reds) if reds else 0.0
    if khipu_ok and panini_ok and best_red >= 5.0:
        out["H20-C2"] = "CONFIRMED"
    elif khipu_ok and panini_ok:
        out["H20-C2"] = "PARTIAL"
    else:
        out["H20-C2"] = "FALSIFIED"

    return out


def validate_results_document(doc: Any) -> Dict[str, Any]:
    """Fail-closed semantic, statistical, exact-operator, and cryptographic verification."""
    validate_json_tree_clean(doc)
    require_ok(type(doc) is dict, "BAD_ROOT", "Document root must be dict")
    req_keys = (
        "schema",
        "prereg_w20_sha256",
        "dataset_prefix",
        "seed",
        "n_nulls",
        "energy_power_status",
        "privacy_and_shutoff_receipt",
        "summary",
        "hypotheses",
        "payload_sha256",
        "results_sha256",
    )
    for k in req_keys:
        require_ok(k in doc, "MISSING_KEY", f"Missing required key {k}")
    require_ok(doc["schema"] == SCHEMA_S151_RESULTS, "BAD_SCHEMA", "Schema mismatch")
    require_ok(doc["prereg_w20_sha256"] == PREREG_W20_SHA256, "BAD_PREREG", "PREREG-W20 SHA mismatch")
    require_ok(
        doc["energy_power_status"] == "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        "BAD_ENERGY_STATUS",
        "Energy policy status mismatch",
    )
    require_ok(type(doc["n_nulls"]) is int and doc["n_nulls"] >= 100, "TOO_FEW_NULLS", "n_nulls must be >= 100")

    verify_privacy_and_shutoff(doc["privacy_and_shutoff_receipt"])

    hyps = doc["hypotheses"]
    require_ok(type(hyps) is dict, "BAD_HYPS", "hypotheses must be dict")
    for hk in ALL_HYP_KEYS:
        require_ok(hk in hyps and type(hyps[hk]) is dict, "MISSING_HYP", f"Missing hypothesis {hk}")

    verify_exact_operators(hyps)

    # Recompute exact Holm-Bonferroni p-values and verify every reported p_holm & verdict!
    p_raws = {hk: float(hyps[hk]["p_raw"]) for hk in STOCHASTIC_KEYS}
    exp_holm = holm_bonferroni(p_raws)
    summary = doc["summary"]
    require_ok(type(summary) is dict, "BAD_SUMMARY", "summary must be dict")
    got_holm = summary.get("holm_bonferroni_pvals")
    require_ok(type(got_holm) is dict, "BAD_HOLM", "holm_bonferroni_pvals must be dict")
    for hk in STOCHASTIC_KEYS:
        require_ok(
            abs(float(got_holm[hk]) - exp_holm[hk]) <= 1e-6
            and abs(float(hyps[hk]["p_holm"]) - exp_holm[hk]) <= 1e-6,
            "HOLM_MISMATCH",
            f"Holm p-value mismatch for {hk}",
        )

    exp_verdicts = _expected_verdicts(hyps, exp_holm)
    got_verdicts = summary.get("verdicts")
    require_ok(type(got_verdicts) is dict, "BAD_VERDICTS", "verdicts must be dict")
    for hk in ALL_HYP_KEYS:
        require_ok(
            got_verdicts.get(hk) == exp_verdicts[hk] and hyps[hk].get("verdict") == exp_verdicts[hk],
            "VERDICT_MISMATCH",
            f"Law-4 verdict mismatch for {hk}: got {got_verdicts.get(hk)}, expected {exp_verdicts[hk]}",
        )

    # Dual cryptographic SHA-256 verification
    payload = {k: doc[k] for k in doc if k not in ("payload_sha256", "results_sha256")}
    exp_p_sha = hashlib.sha256(_canonical_json_bytes(payload)).hexdigest()
    got_p_sha = doc["payload_sha256"]
    require_ok(
        type(got_p_sha) is str and hmac.compare_digest(got_p_sha, exp_p_sha),
        "PAYLOAD_SHA_MISMATCH",
        "payload_sha256 mismatch",
    )
    body = dict(payload)
    body["payload_sha256"] = exp_p_sha
    exp_r_sha = hashlib.sha256(_canonical_json_bytes(body)).hexdigest()
    got_r_sha = doc["results_sha256"]
    require_ok(
        type(got_r_sha) is str and hmac.compare_digest(got_r_sha, exp_r_sha),
        "RESULTS_SHA_MISMATCH",
        "results_sha256 mismatch",
    )

    return {
        "status": "PASS",
        "verdicts": exp_verdicts,
        "results_sha256": exp_r_sha,
    }


def check_results_file(path: Path) -> Dict[str, Any]:
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, ValueError, RecursionError) as exc:
        raise S151VerifyError("READ_OR_JSON_ERR", f"Failed to load JSON: {exc}") from exc
    return validate_results_document(data)


def build_selftest_fixture() -> Dict[str, Any]:
    """Deterministic pure-stdlib contract fixture verifying all verifier pathways."""
    p_raws = {
        "H20-A1": 0.000999,
        "H20-A2": 0.000999,
        "H20-B1": 0.000999,
        "H20-B2": 0.45,
        "H20-B3": 0.000999,
        "H20-C1": 0.000999,
    }
    p_h = holm_bonferroni(p_raws)
    hyps: Dict[str, Any] = {
        "H20-A1": {
            "primary_stability_ratio": 3.2,
            "auroc_ir_real_vs_noise": 0.99,
            "p_raw": p_raws["H20-A1"],
            "p_holm": p_h["H20-A1"],
            "verdict": "CONFIRMED",
        },
        "H20-A2": {
            "heldout_schur_r2": 0.65,
            "interior_temporal_snr_ratio": 2.0,
            "interior_mean_lag1_acorr": 0.7,
            "p_raw_spatial_null": 0.5,
            "exact_q_haynsworth_inertia_additivity": True,
            "inertia_full_12x12": [12, 0, 0],
            "inertia_interior_4x4": [4, 0, 0],
            "inertia_schur_boundary_8x8": [8, 0, 0],
            "p_raw": p_raws["H20-A2"],
            "p_holm": p_h["H20-A2"],
            "verdict": "PARTIAL",
        },
        "H20-B1": {
            "qin_maya_crt_beat_witnesses": [
                {
                    "rpm1": 3400,
                    "rpm2": 3300,
                    "f1_hz_q": "170/3",
                    "f2_hz_q": "55/1",
                    "beat_hz_q": "5/3",
                    "crt_phase_sync_s_q": "3/5",
                }
            ],
            "p_raw": p_raws["H20-B1"],
            "p_holm": p_h["H20-B1"],
            "verdict": "CONFIRMED",
        },
        "H20-B2": {
            "stratum_all_peaks": {
                "mean_53tet_cents_cmpPower": 5.5,
                "mean_12tet_cents_cmpPower": 24.0,
                "sample_pairs_exact_cmpPower": [{"ratio_q": "3/2", "k53": 31, "k12": 7}],
            },
            "stratum_mains_excluded": {
                "mean_53tet_cents_cmpPower": 5.6,
                "mean_12tet_cents_cmpPower": 24.5,
                "sample_pairs_exact_cmpPower": [{"ratio_q": "4/3", "k53": 22, "k12": 5}],
            },
            "p_raw": p_raws["H20-B2"],
            "p_holm": p_h["H20-B2"],
            "verdict": "FALSIFIED",
        },
        "H20-B3": {
            "psd_violations": 0,
            "exact_q_session_mean_fan_hermitian_inertia": [3, 0, 0],
            "directional_vs_diffuse_reff_gap": 1.1,
            "n_transients_fitted": 2,
            "p_raw_transient_damping_diff": 1.0,
            "p_raw": p_raws["H20-B3"],
            "p_holm": p_h["H20-B3"],
            "verdict": "PARTIAL",
        },
        "H20-C1": {
            "n_pairs_surviving_both_nulls_holm_001": 2,
            "cech_h1_nonzero_holonomy_count": 5,
            "p_raw": p_raws["H20-C1"],
            "p_holm": p_h["H20-C1"],
            "verdict": "CONFIRMED",
        },
        "H20-C2": {
            "khipu_tree_checksum": {
                "tamper_trials": 200,
                "tamper_detected": 200,
                "tamper_escapes": 0,
            },
            "thermal_governor_live_replay": {
                "default_70_78_85_ladder": {"reduction_ratio": 10.0},
                "operating_band_2c_deadband": {"reduction_ratio": 8.0},
                "operating_band_5c_deadband": {"reduction_ratio": 12.0},
            },
            "panini_c1p_live_replay": {
                "monotone_thermal_regimes": {
                    "spine_len": 32,
                    "tag_count": 4,
                    "c1p_admissible": True,
                    "naive_bitset_bits": 128,
                    "c1p_descriptor_bits": 40,
                    "compression_ratio_q": "16/5",
                    "compression_ratio_float": 3.2,
                }
            },
            "p_raw": 0.0,
            "p_holm": 0.0,
            "verdict": "CONFIRMED",
        },
    }
    payload: Dict[str, Any] = {
        "schema": SCHEMA_S151_RESULTS,
        "prereg_w20_sha256": PREREG_W20_SHA256,
        "dataset_prefix": "selftest_",
        "seed": 20261126,
        "n_nulls": 1000,
        "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        "privacy_and_shutoff_receipt": {
            "start_epoch_s": 1795689600.0,
            "stop_epoch_s": 1795693499.0,
            "hard_stop_epoch_s": ABSOLUTE_HARD_STOP_EPOCH,
            "stopped_before_hard_stop": True,
            "video_handles_after_close": 0,
            "raw_media_files_count": 0,
            "passive_zero_output_enforced": True,
            "zero_power_energy_reads": True,
            "zero_ssid_mac_reads": True,
        },
        "summary": {
            "holm_bonferroni_pvals": p_h,
            "verdicts": {k: hyps[k]["verdict"] for k in ALL_HYP_KEYS},
        },
        "hypotheses": hyps,
    }
    p_sha = hashlib.sha256(_canonical_json_bytes(payload)).hexdigest()
    doc = dict(payload)
    doc["payload_sha256"] = p_sha
    doc["results_sha256"] = hashlib.sha256(_canonical_json_bytes(doc)).hexdigest()
    return doc


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Track S151 pure-stdlib fail-closed verifier"
    )
    group = parser.add_mutually_exclusive_group(required=False)
    group.add_argument("--selftest", action="store_true", help="Run pure-stdlib selftest (default)")
    group.add_argument("--check", type=Path, help="Fail-closed verify a results JSON file")
    args = parser.parse_args(argv)
    try:
        if args.check is not None:
            res = check_results_file(args.check)
            sys.stdout.write(json.dumps(res, indent=2, sort_keys=True) + "\n")
            return 0
        fixture = build_selftest_fixture()
        res = validate_results_document(fixture)
        sys.stdout.write(json.dumps(res, indent=2, sort_keys=True) + "\n")
        return 0
    except S151VerifyError as exc:
        sys.stderr.write(f"ERROR: {exc}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
