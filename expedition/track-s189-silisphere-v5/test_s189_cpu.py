#!/usr/bin/env python3
"""Pure-CPU Unit, R4 Parity, Pure-Q, Source-Hygiene, and Negative Control Suite for Track S189."""
from __future__ import annotations

from fractions import Fraction
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from typing import Any, Dict, List
import zlib

TRACK_DIR = Path(__file__).resolve().parent

HAD_16_3_STRINGS = (
    "++++++++++++++++",
    "+-+-+-+-+-+-+-+-",
    "++--++--++--++--",
    "+--++--++--++--+",
    "++++----++++----",
    "+-+--+-++-+--+-+",
    "++----++++----++",
    "+--+-++-+--+-++-",
    "++++++++--------",
    "+++-+------+-+++",
    "++-+---+--+-+++-",
    "++---++---+++--+",
    "+-++-+---+--+-++",
    "+-+---++-+-+++--",
    "+--++-+--++--+-+",
    "+---++-+-+++--+-",
)


def _require(cond: bool, msg: str) -> None:
    if cond is not True:
        raise ValueError(msg)


def _load_verifier() -> Any:
    vp = TRACK_DIR / "train_and_verify_s189_silisphere.py"
    spec = importlib.util.spec_from_file_location("train_and_verify_s189_silisphere", str(vp))
    _require(spec is not None and spec.loader is not None, "Cannot load verifier module")
    mod = importlib.util.module_from_spec(spec)
    sys.modules["train_and_verify_s189_silisphere"] = mod
    spec.loader.exec_module(mod)
    return mod


def _check_pure_q_hadamards_and_v5_ortho() -> Dict[str, Any]:
    h4 = [[Fraction(v) for v in r] for r in ((1, 1, 1, 1), (1, -1, 1, -1), (1, 1, -1, -1), (1, -1, -1, 1))]
    for i in range(4):
        for j in range(4):
            _require(sum(h4[i][k] * h4[j][k] for k in range(4)) == (Fraction(4) if i == j else Fraction(0)), "H4 orth fail")

    slo = [[Fraction(1 if ch == "+" else -1) for ch in row] for row in HAD_16_3_STRINGS]
    for i in range(16):
        for j in range(16):
            _require(sum(slo[i][k] * slo[j][k] for k in range(16)) == (Fraction(16) if i == j else Fraction(0)), "Sloane Had.16.3 orth fail")

    # Exhaustive 260x260 zero-alias orthogonality of H_2 x (H_256 x bent4) over Z^512
    masks: List[int] = []
    all256 = (1 << 256) - 1
    for tok_id in range(260):
        b_u8 = tok_id & 0xFF
        sp_bit = (tok_id >> 8) & 1
        mlo = 0
        for d in range(256):
            lane = d & 31
            db = d ^ ((lane & 7) << 5)
            b4 = ((lane & 3) & ((lane >> 2) & 3)).bit_count() & 1
            if (((b_u8 & db).bit_count() ^ b4) & 1) == 1:
                mlo |= (1 << d)
        mhi = mlo if sp_bit == 1 else (mlo ^ all256)
        masks.append(mlo | (mhi << 256))

    _require(len(set(masks)) == 260, "Alias collision in H_2 x (H_256 x bent4)")
    max_off = 0
    for i in range(260):
        mi = masks[i]
        for j in range(i + 1, 260):
            dp = abs(512 - 2 * (mi ^ masks[j]).bit_count())
            if dp > max_off:
                max_off = dp
    _require(max_off == 0, f"Non-zero off-diag dot: {max_off}")
    return {"unique_vectors": 260, "max_offdiag_dot": max_off, "hadamard_orth_exact_q": True}


def _check_monarch3_paths() -> Dict[str, int]:
    def _stage(z: List[int], ng: int, opg: int, ipg: int) -> List[int]:
        out = [0] * (ng * opg)
        for g in range(ng):
            acc = sum(z[g::ng])
            out[g * opg : (g + 1) * opg] = [acc] * opg
        return out

    min_p, max_p = 512, 0
    for col in range(512):
        e = [1 if i == col else 0 for i in range(512)]
        s3 = _stage(_stage(_stage(e, 16, 16, 32), 16, 16, 16), 16, 16, 16)
        _require(len(s3) == 256, "Monarch-3 output len mismatch")
        min_p = min(min_p, min(s3))
        max_p = max(max_p, max(s3))
    _require(min_p == 16 and max_p == 16, f"Expected 16 paths everywhere, got [{min_p}, {max_p}]")
    return {"min_paths": min_p, "max_paths": max_p}


def _check_source_hygiene() -> Dict[str, int]:
    home_needle = "/ho" + "me/"
    back_needle = "back" + "ward("
    assert_re = re.compile(r"(?m)^\s*assert\b")
    scanned = 0
    for p in sorted(TRACK_DIR.iterdir()):
        if not p.is_file() or p.suffix not in (".py", ".hpp", ".cu", ".json", ".md"):
            continue
        txt = p.read_text(encoding="utf-8")
        scanned += 1
        _require(home_needle not in txt, f"Host path leak in {p.name}")
        if p.suffix == ".py" and p.name in ("modeling_silisphere_v5.py", "run_e2e_inference.py"):
            _require(assert_re.search(txt) is None, f"Bare assert forbidden in {p.name}")
            _require(back_needle not in txt, f"Unexpected gradient call in inference file {p.name}")
        if p.suffix == ".py":
            _require(assert_re.search(txt) is None, f"Bare assert forbidden in {p.name}")
    return {"files_scanned": scanned}


def _check_negative_controls(mod: Any) -> Dict[str, bool]:
    prereg = json.loads((TRACK_DIR / "PREREG_W22_SILISPHERE_V5.json").read_text(encoding="utf-8"))
    mod.verify_prereg_anchors(prereg, check_external_deps=True)
    dry = mod.run_ast_scope_audit(sorted(TRACK_DIR.glob("*.py")))
    _require(dry["files_checked"] >= 4, "Missing py files in AST audit")
    mock_arm = {
        "med_ms": 0.42, "std_ms": 0.002, "iqr_ms": 0.003, "toks": 2380.95, "nvml_avg_power_w": 46.5,
        "energy_j_per_tok": 0.0195, "energy_tok_per_j": 51.2,
        "energy_wh_run": 0.02, "peak_temp_c": 65.0, "nvml_hz": 100.0, "nvml_samples": 160,
    }
    raw_base = {
        "prereg_sha256": hashlib.sha256((TRACK_DIR / "PREREG_W22_SILISPHERE_V5.json").read_bytes()).hexdigest(),
        "sass_audit": {"bench_kernels": 14, "bench_max_reg": 40, "bench_max_stack": 0, "bench_max_local": 0, "bench_ldl_stl": 0, "so_kernels": 14, "so_max_reg": 40, "so_max_stack": 0, "so_max_local": 0, "so_ldl_stl": 0},
        "input_ortho": {"unique_input_vectors": 260, "input_aliases": 0, "max_offdiag_dot": 0},
        "quality_and_quant": {
            "d_model": 512, "n_heads": 16, "n_layers": 6, "d_ff": 800,
            "source_checkpoint_mode": "mock", "source_safetensors_sha256": "0" * 64,
            "strict_corpus_doc_overlap_count": 0, "split_disjoint_verified": True,
            "train_slice_bytes": 18336511, "cal_slice_bytes": 65536, "eval_used_bytes": 131072,
            "train_steps": 600, "train_tokens": 19660800, "train_wall_s": 1000.0,
            "v4_t8192_nll": 1.9, "v4_t8192_bpb": 2.74, "v4_t8192_ppl": 6.68,
            "v5_bf16_t8192_nll": 1.8, "v5_bf16_t8192_bpb": 2.6, "v5_bf16_t8192_ppl": 6.1,
            "block_h4_avg_sqnr_db": 23.0, "cal_block_h4_nll": 1.85, "cal_block_h4_bpb": 2.67,
            "sloane_had16_avg_sqnr_db": 24.0, "cal_sloane_had16_nll": 1.84, "cal_sloane_had16_bpb": 2.66,
            "selected_had_mode": 1, "selected_had_name": "Sloane-Had16.3", "syndrome_errors": 0,
            "final_v5_t8192_nll": 1.84, "final_v5_t8192_bpb": 2.66, "final_v5_t8192_ppl": 6.3,
            "es_polish": {"cal_chunks": 8, "before_cal_nll": 1.9, "after_cal_nll": 1.89, "es_kept": True},
            "loopcd_calibration": {"best_omega": 0.1, "loopcd_k_selected": 2, "cal_k1_nll": 2.0, "cal_selected_nll": 1.99, "eval_k1_t512_bpb": 2.9, "eval_k2_t512_bpb": 2.89},
        },
        "parity_and_safety": {
            "b1_k1": {"max_abs_err": 1e-4, "top1_match_str": "32/32"},
            "b1_k2_loopcd": {"max_abs_err": 1e-4, "top1_match_str": "32/32", "max_delta_vs_k1": 0.1, "probe_omega": 0.1},
            "wb_toggled_max_delta": 0.1, "bos_contract_rejected_non256": True, "bos_oob_batch_rejected": True,
            "b16_k1": {"max_abs_err": 1e-4, "top1_match_str": "256/256"},
        },
        "sm86_bench": {
            "dynamic_alloc_1k_bytes": 0, "tree_reduce_max_diff": 0.0,
            "cayley_su2_norm_drift_max": 1e-7, "woodbury_norm_drift_max": 1e-7,
            "woodbury_overhead_pct": 1.5, "woodbury_paired_overhead_pct": 1.45, "woodbury_paired_std_pct": 0.1,
            "secded72_sec_pass": 3, "secded72_sec_total": 3, "secded72_sec_max_diff": 0.0,
            "secded72_b16_sec_pass": 4, "secded72_b16_sec_total": 4, "secded72_b16_sec_max_diff": 0.0,
            "secded72_ecc_pass": 1, "secded72_ded_pass": 3, "secded72_ded_total": 3,
            "ded_zero_logits_and_rollback_verified": True,
            "iris_trap_pass": 1, "bos_oob_batch_trap_pass": 1, "b16_speedup_vs_b1": 8.0,
            "arms": {"b1_k1_wb0": mock_arm, "b1_k1_wb1": mock_arm, "b1_k2_loopcd": mock_arm, "b16_k1_wb1": mock_arm},
        },
        "staging": {"slhs_bytes": 1, "slhs_sha256": "0" * 64, "safetensors_bytes": 1, "safetensors_sha256": "1" * 64, "sha256sums_count": 9},
    }

    raw_reg49 = json.loads(json.dumps(raw_base))
    raw_reg49["sass_audit"]["bench_max_reg"] = 49
    g_bad = mod.evaluate_gates_from_raw(prereg, raw_reg49)
    _require(g_bad["KG_HS5_1_build_sass"] is False and g_bad["overall_pass"] is False, "Reg > 48 negative control did not fail")

    raw_k13 = json.loads(json.dumps(raw_base))
    raw_k13["sass_audit"]["bench_kernels"] = 13
    _require(mod.evaluate_gates_from_raw(prereg, raw_k13)["KG_HS5_1_build_sass"] is False, "Kernel count != 14 did not fail")

    raw_b16sec = json.loads(json.dumps(raw_base))
    raw_b16sec["sm86_bench"]["secded72_b16_sec_pass"] = 3
    _require(mod.evaluate_gates_from_raw(prereg, raw_b16sec)["KG_HS5_3_parity_secded_iris_woodbury"] is False, "B=16 SEC 3/4 did not fail")

    raw_wb = json.loads(json.dumps(raw_base))
    raw_wb["sm86_bench"]["woodbury_overhead_pct"] = 3.25
    raw_wb["sm86_bench"]["b16_speedup_vs_b1"] = 3.92
    vd_wb = mod.build_stage2_verdict(prereg, raw_wb)
    rep_wb = mod.build_stage2_report(vd_wb, prereg)
    _require(
        vd_wb["gates"]["KG_HS5_3_parity_secded_iris_woodbury"] is False
        and vd_wb["gates"]["KG_HS5_4_nvml_perf_energy"] is False
        and "3.250% > 3.000% (FAIL)" in rep_wb
        and "3.92x < 4.00x (FAIL)" in rep_wb
        and "<= 3.000%" not in rep_wb
        and ">= 4.00x (FAIL)" not in rep_wb,
        "H1/R2-L1 report inequality negative control failed",
    )

    raw_lcd = json.loads(json.dumps(raw_base))
    raw_lcd["quality_and_quant"]["loopcd_calibration"]["cal_selected_nll"] = 2.05
    _require(mod.evaluate_gates_from_raw(prereg, raw_lcd)["KG_HS5_2_quality_ortho_ablation"] is False, "Degrading LoopCD did not fail")

    # R2-H1 check: verify arena & modeling distinguish IEEE CRC-32 header golden from Murmur3-fmix32 device digest
    arena_txt = (TRACK_DIR / "silisphere_v5_arena.hpp").read_text(encoding="utf-8")
    mod_txt = (TRACK_DIR / "modeling_silisphere_v5.py").read_text(encoding="utf-8")
    _require("iris_finalize_fmix32" in arena_txt and "iris_finalize_crc32" not in arena_txt, "R2-H1 arena finalize rename missing")
    _require("validate_batch_prompt_contract" in arena_txt, "R2-M2 shared prompt contract helper missing")
    _require("compute_slhs_step_device_iris_fmix32" in mod_txt and "compute_slhs_step_device_iris_crc32" not in mod_txt, "R2-H1 modeling rename missing")

    # R2-M3 fail-closed E2E --verify negative controls (0 PyTorch)
    e2e_py = str(TRACK_DIR / "run_e2e_inference.py")
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = ""
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    with tempfile.TemporaryDirectory(prefix="s189_e2e_neg_") as td:
        td_p = Path(td)
        st_bytes = b"mock-safetensors-payload"
        payload = b"\x01" * 64
        p_crc = zlib.crc32(payload) & 0xFFFFFFFF
        meta25 = [
            0x534C4853, 1, 3, 512, 16, 6, 800, 32, 8, 4, 260, 256, 256, 0, 4, 9,
            *struct.unpack("<6I", struct.pack("<6f", 0.25, 0.90, 0.15, 0.25, 0.0, 8.0)),
            p_crc, len(payload), 0,
        ]
        g_crc = zlib.crc32(struct.pack("<25I", *meta25)) & 0xFFFFFFFF
        hdr = struct.pack(
            "<16I6f2IQ6I",
            *meta25[:16], 0.25, 0.90, 0.15, 0.25, 0.0, 8.0,
            g_crc, p_crc, len(payload), 0, 0, 0, 0, 0, 0,
        )
        slhs_blob = hdr + payload
        (td_p / "model.safetensors").write_bytes(st_bytes)
        (td_p / "silisphere_v5_15m.slhs").write_bytes(slhs_blob)
        cfg_ok = {"iris_golden_crc32": f"0x{g_crc:08x}", "iris_step_device_fmix32": "0xdfaf7365"}
        (td_p / "config.json").write_text(json.dumps(cfg_ok), encoding="utf-8")
        rcpt_ok = {
            "schema": "silisphere.v5.hf_release_receipt.v1",
            "status": "FAIL_GATE_WOODBURY_AND_B16_SPEEDUP",
            "overall_pass": False,
            "gates": {
                "g1_build_sass": True,
                "g2_quality_ortho_ablation": True,
                "g3_parity_secded_iris_woodbury": False,
                "g4_nvml_perf_energy": False,
                "overall_pass": False,
                "status": "FAIL_GATE_WOODBURY_AND_B16_SPEEDUP",
            },
            "model_safetensors_sha256": hashlib.sha256(st_bytes).hexdigest(),
            "model_safetensors_bytes": len(st_bytes),
            "slhs_sha256": hashlib.sha256(slhs_blob).hexdigest(),
            "slhs_bytes": len(slhs_blob),
            "iris_golden_crc32": f"0x{g_crc:08x}",
            "iris_step_device_fmix32": "0xdfaf7365",
            "iris_device_digest_alg": "murmur3-fmix32-sum-xor",
            "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        }
        (td_p / "verification_receipt.json").write_text(json.dumps(rcpt_ok), encoding="utf-8")

        r_ok = subprocess.run([sys.executable, "-I", "-B", e2e_py, "--model-dir", str(td_p), "--verify-manifest-only"], capture_output=True, text=True, env=env, check=False)
        _require(r_ok.returncode == 0 and '"passed": true' in r_ok.stdout, f"Valid manifest verify failed: {r_ok.stderr}")

        rcpt_no_slhs = dict(rcpt_ok)
        rcpt_no_slhs.pop("slhs_sha256")
        (td_p / "verification_receipt.json").write_text(json.dumps(rcpt_no_slhs), encoding="utf-8")
        r_nosha = subprocess.run([sys.executable, "-I", "-B", e2e_py, "--model-dir", str(td_p), "--verify"], capture_output=True, text=True, env=env, check=False)
        _require(r_nosha.returncode != 0 and "MISSING_SLHS_SHA256" in r_nosha.stderr, "Omitted slhs_sha256 must fail closed")

        (td_p / "verification_receipt.json").write_text(json.dumps(rcpt_ok), encoding="utf-8")
        (td_p / "silisphere_v5_15m.slhs").unlink()
        r_miss = subprocess.run([sys.executable, "-I", "-B", e2e_py, "--model-dir", str(td_p), "--verify"], capture_output=True, text=True, env=env, check=False)
        _require(r_miss.returncode != 0 and "MISSING_SLHS" in r_miss.stderr, "Missing .slhs must fail closed")

    return {
        "neg_reg49_rejected": True,
        "neg_kernel_count_rejected": True,
        "neg_b16_sec_rejected": True,
        "neg_h1_report_ineq_ok": True,
        "neg_degrading_loopcd_rejected": True,
        "r2_h1_iris_fmix32_ok": True,
        "r2_m3_e2e_fail_closed_ok": True,
    }


def main() -> int:
    mod = _load_verifier()
    ortho = _check_pure_q_hadamards_and_v5_ortho()
    mon3 = _check_monarch3_paths()
    hyg = _check_source_hygiene()
    ast_res = mod.run_ast_scope_audit(sorted(TRACK_DIR.glob("*.py")))
    dry_res = mod.run_mock_verdict_dryrun()
    neg_res = _check_negative_controls(mod)
    out = {
        "cpu_test_pass": True,
        "ortho": ortho,
        "monarch3": mon3,
        "hygiene": hyg,
        "ast": ast_res,
        "mock_dryrun": dry_res,
        "neg_controls": neg_res,
    }
    sys.stdout.write(json.dumps(out, indent=2, sort_keys=True, ensure_ascii=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
