#!/usr/bin/env python3
"""Independent zero-shared-code SymPy + live-mirror IR + adversarial red-team check for AUDIT-074.

Target: [REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round8/arm3-inkling-loom/
Read-only mirror: [REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round8/repos/inkling-loom/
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

ARM3_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round8/arm3-inkling-loom")
REPO_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round8/repos/inkling-loom")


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


def _verify_mirror_and_ir_anchors(mod: Any, cert: dict[str, Any]) -> dict[str, Any]:
    # 1. Verify all 14 pinned files byte-for-byte directly on disk
    all_pinned = mod.PINNED_EXECUTABLE_AND_CONFIG_FILES + mod.PINNED_METADATA_FILES
    files_ok = 0
    for item in all_pinned:
        p = REPO_DIR / item["path"]
        raw = p.read_bytes()
        if len(raw) == item["bytes"] and hashlib.sha256(raw).hexdigest() == item["sha256"]:
            files_ok += 1

    # 2. Verify model.json.lock actually has scope="assets" and 3 files (0 executables)
    lock_obj = json.loads((REPO_DIR / "model.json.lock").read_text(encoding="utf-8"))
    lock_scope_assets = (
        lock_obj.get("scope") == "assets"
        and len(lock_obj.get("files", [])) == 3
        and sum(e["size"] for e in lock_obj["files"]) == 18044280951
    )

    # 3. Verify executable line 1 on 3 of 5 program/*.loom
    l1_exec = [
        f"program/{fn}"
        for fn in ("control.loom", "llm.loom", "prepare.loom", "service.loom", "storage.loom")
        if not (REPO_DIR / "program" / fn).read_text(encoding="utf-8").splitlines()[0].startswith("//")
    ]

    # 4. Verify live IR bugs verbatim
    ctrl = (REPO_DIR / "program/control.loom").read_text(encoding="utf-8")
    llm = (REPO_DIR / "program/llm.loom").read_text(encoding="utf-8")
    prep = (REPO_DIR / "program/prepare.loom").read_text(encoding="utf-8")
    stor = (REPO_DIR / "program/storage.loom").read_text(encoding="utf-8")
    hw = (REPO_DIR / "head_weights.loom").read_text(encoding="utf-8")
    info = json.loads((REPO_DIR / "info.json").read_text(encoding="utf-8"))
    lcfg = json.loads((REPO_DIR / "llm_config.json").read_text(encoding="utf-8"))
    rep = (REPO_DIR / "REPORT.md").read_text(encoding="utf-8")

    # LOOM-IR-01: control sets bit 30, llm never masks 1073741823
    ir01_ok = (
        "%logits_flag = scalar.constant 1073741824 : i32" in ctrl
        and "%flagged_top_k = scalar.ori %current_top_k, %logits_flag : i32" in ctrl
        and "1073741823" not in llm
        and "%k_small = scalar.minsi %top_k_raw, %c64_i32 : i32" in llm
    )

    # LOOM-IR-02: g_logits_export in llm_advance only, absent from llm_verify
    adv_i = llm.index("command.def public target(@device) @llm_advance()")
    ver_i = llm.index("command.def public target(@device) @llm_verify()")
    wrm_i = llm.index("command.def public target(@device) @llm_dflash_warm()")
    ir02_ok = (
        "kernel.launch @g_logits_export" in llm[adv_i:ver_i]
        and "kernel.launch @g_logits_export" not in llm[ver_i:wrm_i]
    )

    # LOOM-IR-04: prepare.loom hardcodes block_tokens = 8
    ir04_ok = "%block_tokens = scalar.constant 8 : i64" in prep

    # LOOM-IR-05: g_ink_sconv_replay_all caps row < 16 while prepare permits 1048576
    sc_i = llm.index('kernel.def export("g_ink_sconv_replay_all")')
    sc_end = llm.index("kernel.return", sc_i)
    ir05_ok = (
        "%c16_r = index.constant 16 : index" in llm[sc_i:sc_end]
        and "index.cmp ult, %row, %c16_r" in llm[sc_i:sc_end]
        and "range(%rows, 1, 1048576)" in prep
    )

    # Provenance split-brain + DevLab vs named-machine contradiction
    prov_ok = (
        lcfg["generator"]["hrx_loom"] == "unknown"
        and lcfg["sdk"]["hrx_loom"] == "0.2.0"
        and lcfg["generator"]["kit"]["modified"] is True
        and lcfg["generator"]["dirty_choices"] == ["moe.decode.rows_per_wg"]
        and "devlab-perf" in rep
        and info["devices"]["strix-halo"]["performance"]["sessions"][0]["source"] == "machine"
    )

    # Storage & head_weights verbatim constants
    const_ok = (
        "%recurrent_bytes = scalar.constant 174227456 : i64" in stor
        and "%carry_stride = scalar.constant 8404992 : i64" in stor
        and "%hidden_row = scalar.constant 36864 : i64" in stor
        and "%sc_cap_size = index.constant 163577856 : offset" in llm
        and "%nb0 = scalar.constant 14404176 : i64" in hw
    )

    # Canonical SHA check on committed certificate
    body = {k: v for k, v in cert.items() if k != "canonical_sha256"}
    canon_sha = hashlib.sha256(json.dumps(body, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()

    return {
        "cert_zero_floats": not _has_any_float(cert),
        "cert_canonical_sha_match": (canon_sha == cert["canonical_sha256"]),
        "pinned_files_ok": files_ok,
        "pinned_files_total": len(all_pinned),
        "lockfile_scope_assets_3_files": lock_scope_assets,
        "executable_line1_files": l1_exec,
        "ir01_bit30_confirmed": ir01_ok,
        "ir02_logits_missing_verify_confirmed": ir02_ok,
        "ir04_block8_confirmed": ir04_ok,
        "ir05_sconv_row16_confirmed": ir05_ok,
        "prov_split_brain_confirmed": prov_ok,
        "memory_and_head_constants_confirmed": const_ok,
    }


def _verify_sympy_math(mod: Any, cert: dict[str, Any]) -> dict[str, Any]:
    # 1. Theorem S1: independent 32-bit counter hash from llm.loom:18083-18104
    def _u24_indep(seed: int, pos: int) -> sp.Rational:
        m = 0xFFFFFFFF
        h = (((seed & m) * 0x9E3779B9) & m) ^ (((pos & m) * 0x85EBCA6B) & m)
        h ^= h >> 16
        h = (h * 0x7FEB352D) & m
        h ^= h >> 15
        h = (h * 0x846CA68B) & m
        h ^= h >> 16
        return sp.Rational(h >> 8, 1 << 24)

    prng_32_match = all(
        Fraction(_u24_indep(s, 18).p, _u24_indep(s, 18).q) == mod.loom_counter_prng_u24(s, 18)
        for s in range(1, 33)
    )

    # 2. Theorem S2: SymPy exact LKM vs Loom greedy & indep on Uniform(64) and skewed
    p_sk = [sp.Rational(1, 2), sp.Rational(1, 4), sp.Rational(1, 8), sp.Rational(1, 8)]
    q_sk = [sp.Rational(2, 5), sp.Rational(3, 10), sp.Rational(3, 20), sp.Rational(3, 20)]
    alpha_lkm_sk = sum(sp.Min(a, b) for a, b in zip(p_sk, q_sk))
    alpha_loom_sk = p_sk[0]  # argmax q is idx 0
    alpha_indep_sk = sum(a * b for a, b in zip(p_sk, q_sk))
    s2_c = cert["module_2_speculative_theory_and_ir_bugs"]["theorem_s2_lkm_vs_loom_skewed_drafter"]
    s2_ok = (
        s2_c["alpha_lkm"] == f"{alpha_lkm_sk.p}/{alpha_lkm_sk.q}" == "9/10"
        and s2_c["alpha_loom_greedy_match"] == f"{alpha_loom_sk.p}/{alpha_loom_sk.q}" == "1/2"
        and s2_c["alpha_indep_match"] == f"{alpha_indep_sk.p}/{alpha_indep_sk.q}" == "5/16"
        and s2_c["lkm_to_loom_ratio"] == "9/5"
    )

    # 3. LOOM-IR-03 (scry#4): head_count=64, head_mass=1/2, top_p=9/10 -> ceil(57.6)=58 kept, dropped = 1 - 58/128 = 35/64
    tv_ir03 = sp.Rational(1) - sp.Rational(58, 128)
    ir03_ok = (
        cert["module_2_speculative_theory_and_ir_bugs"]["loom_ir_03_scry_top_k64_tail_distortion"]["dropped_true_mass_tv"]
        == f"{tv_ir03.p}/{tv_ir03.q}"
        == "35/64"
    )

    # 4. Module 3: Q8_0 -> Q4_0 geometry + 1/8 asymmetric clipping + argmax flip
    blocks = (200058 * 2304) // 32
    q8_b = blocks * 34
    q4_b = blocks * 18
    q8_pad_b = (201024 * 2304 // 32) * 34
    m3 = cert["module_3_proposal_head_q8_to_q4"]
    mod3_ok = (
        m3["q8_blocks"] == blocks == 14404176
        and m3["q8_bytes_unpadded"] == q8_b == 489741984
        and m3["q8_bytes_padded"] == q8_pad_b == 492106752
        and m3["q4_bytes_prepared"] == q4_b == 259275168
        and m3["compression_ratio"] == "9/17"
        and m3["bandwidth_savings_ratio"] == "8/17"
        and m3["asymmetric_clipping_witness"]["negative_extreme_relative_loss"] == "1/8"
        and m3["argmax_flip_witness"]["logit_a_exact"] == "8/1"
        and m3["argmax_flip_witness"]["logit_b_exact"] == "15/2"
        and m3["argmax_flip_witness"]["logit_a_q4"] == "7/1"
        and m3["argmax_flip_witness"]["logit_b_q4"] == "15/2"
    )

    # 5. Module 4: MoE coupon collector E=128, k=8 + apples-to-oranges + memory geometry
    def _eu(m: int) -> sp.Rational:
        return sp.Rational(128) * (1 - sp.Rational(120, 128) ** m)

    u1, u2, u4, u8 = _eu(1), _eu(2), _eu(4), _eu(8)
    bw_d1 = sp.Rational(985, 10) * sp.Rational(1602, 1000) / sp.Rational(1127, 10)
    moe_share = (bw_d1 - 1) / (u2 / u1 - 1)
    bw_4 = (1 - moe_share) + moe_share * (u4 / u1)
    bw_8 = (1 - moe_share) + moe_share * (u8 / u1)
    be_4 = bw_8 / bw_4 - 1
    s4_ceil = sp.Rational(985, 10) * 4 / bw_4
    s4_eff = sp.Rational(846, 10) / s4_ceil * 100

    m4 = cert["module_4_roofline_moe_and_geometry"]
    moe_c = m4["moe_coupon_collector_e128_k8"]
    geom_c = m4["looped_core_memory_geometry"]

    # Independent memory geometry derivation
    sconv_tot = 48 * 3 * (1024 + 1024 + 2304 + 2304) * 4
    swa_tot = 40 * 1040 * (8 * 128 * 2) * 2
    rec_tot = sconv_tot + swa_tot
    sc_cap = 16 * 8 * 48 * 6656 * 4
    carry_s = 16384 + 2 * (1024 * 2048 * 2)
    tap_r = 4 * 2304 * 4

    mod4_ok = (
        moe_c["E_U1"] == f"{u1.p}/{u1.q}"
        and moe_c["E_U2"] == f"{u2.p}/{u2.q}"
        and moe_c["E_U4"] == f"{u4.p}/{u4.q}"
        and moe_c["E_U8"] == f"{u8.p}/{u8.q}"
        and moe_c["implied_verify_bw_ratio_depth1"] == f"{bw_d1.p}/{bw_d1.q}"
        and geom_c["recurrent_slot_bytes"] == rec_tot == 174227456
        and geom_c["sc_cap_bytes"] == sc_cap == 163577856
        and geom_c["dspark_carry_stride"] == carry_s == 8404992
        and geom_c["dspark_tap_row_bytes"] == tap_r == 36864
        and m4["apples_to_oranges_decomposition"]["decode_headline_ratio"] == "427/136"
        and m4["apples_to_oranges_decomposition"]["decode_per_pass_ratio"] == "53375/27234"
        and m4["apples_to_oranges_decomposition"]["streams4_draft_off_ratio"] == "423/190"
    )

    # Check prefill_2k exact half-tie
    p2k_med = (sp.Rational(12250, 10) + sp.Rational(12037, 10)) / 2
    p2k_ok = p2k_med == sp.Rational(24287, 20)

    # Note: verify exact numerical values of streams4_indep_ceiling & breakeven
    s4_ceil_str = f"{float(s4_ceil):.2f}"  # only used for local comparison, NOT emitted!
    s4_eff_str = f"{float(s4_eff):.2f}"
    be4_str = f"{float(be_4 * 100):.2f}"
    decimals_match = (
        moe_c["streams4_indep_routing_ceiling_tok_s"] == s4_ceil_str
        and moe_c["streams4_loom_pct_of_indep_ceiling"] == s4_eff_str
        and moe_c["breakeven_acceptance_4streams_pct"] == be4_str
    )

    return {
        "prng_32_seeds_exact_match": prng_32_match,
        "theorem_s2_sympy_ok": s2_ok,
        "ir03_scry_tv_35_64_ok": ir03_ok,
        "module3_q4_0_sympy_ok": mod3_ok,
        "module4_moe_and_geometry_sympy_ok": mod4_ok,
        "prefill_2k_half_tie_exact_ok": p2k_ok,
        "module4_derived_decimals_match": decimals_match,
    }


def _red_team_arm3(mod: Any) -> dict[str, Any]:
    req_execs = {e["path"]: e["sha256"] for e in mod.PINNED_EXECUTABLE_AND_CONFIG_FILES}
    clean_prov = {
        "skills_commit": "e4c91ab2f0d3",
        "hrx_loom_reported": "0.2.0",
        "hrx_loom_sdk": "0.2.0",
        "kit_modified": False,
        "dirty_choices": [],
        "has_kernel_tests_evidence": True,
        "has_logits_evidence": True,
        "method_source_consistent": True,
    }

    bypasses: dict[str, bool] = {}

    # 1. LOOM-BYPASS-01: Corrupted / non-hex passive asset hash in lock_hashes is silently admitted!
    lock_corrupt_asset = dict(req_execs)
    lock_corrupt_asset["@checkpoint/Inkling-2-Mini-UD-Q4_K_XL.gguf"] = "TAMPERED-NOT-EVEN-HEX"
    res1 = mod.verify_loom_lockfile_bundle(lock_corrupt_asset, req_execs, clean_prov)
    bypasses["lockfile_admits_corrupted_nonhex_asset_digest"] = bool(res1.get("passed"))

    # 2. LOOM-BYPASS-02: Placeholder non-version strings ("none", "N/A", "null") pass is_clean_version_str!
    prov_na = dict(clean_prov, hrx_loom_reported="N/A", hrx_loom_sdk="N/A")
    res2 = mod.verify_loom_lockfile_bundle(dict(req_execs), req_execs, prov_na)
    bypasses["lockfile_admits_NA_placeholder_sdk_version"] = bool(res2.get("passed"))

    # 3. LOOM-BYPASS-03: Empty / whitespace-padded executable path key in required_executables admitted!
    bad_req = dict(req_execs)
    bad_req[""] = "a" * 64
    bad_lock = dict(bad_req)
    try:
        res3 = mod.verify_loom_lockfile_bundle(bad_lock, bad_req, clean_prov)
        bypasses["lockfile_admits_empty_path_key_in_required_executables"] = bool(res3.get("passed"))
    except mod.LoomAuditError:
        bypasses["lockfile_admits_empty_path_key_in_required_executables"] = False

    # 4. LOOM-BYPASS-04: Non-string key or empty key in lock_hashes admitted!
    lock_bad_extra = dict(req_execs)
    lock_bad_extra["   "] = "not-a-sha"
    res4 = mod.verify_loom_lockfile_bundle(lock_bad_extra, req_execs, clean_prov)
    bypasses["lockfile_admits_whitespace_extra_key_with_invalid_sha"] = bool(res4.get("passed"))

    return {
        "bypass_count": sum(1 for v in bypasses.values() if v),
        "bypasses": bypasses,
    }


def main() -> int:
    mod = _load_mod("arm3_loom", ARM3_DIR / "inkling_loom_tomography.py")
    cert = json.loads((ARM3_DIR / "inkling_loom_certificate.json").read_text(encoding="utf-8"))
    out = {
        "check_id": "check_066_audit074_inkling_loom",
        "mirror_and_ir": _verify_mirror_and_ir_anchors(mod, cert),
        "sympy_math": _verify_sympy_math(mod, cert),
        "red_team": _red_team_arm3(mod),
    }
    if _has_any_float(out):
        raise RuntimeError("Float leaked in output")
    sys.stdout.write(json.dumps(out, sort_keys=True, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
