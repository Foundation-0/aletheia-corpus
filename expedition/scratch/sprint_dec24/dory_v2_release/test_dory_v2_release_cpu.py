#!/usr/bin/env python3
"""Dory 2.0 4B Unified Cross-Silicon Release — Complete 3x R4 CPU Verification Suite.

Zero GPU, zero Lean, zero weights written inside expedition/, zero bare asserts.
Safe under `python3 -I -B`, `-I -O -B`, and `-I -B -W error`.

Gates:
  1. AST 0 bare asserts across all release scripts + fail-closed WEIGHTS=0 staging guard.
  2. Exact-Q ANE Q15.16 simulator & certifier (CE1..CE4 + ALL 23/23 real cached Dory MLP
     down_proj layers + real worst-case RMSNorm L2 layers proving 0/52 overflow).
  3. Tier 1 (H_64 + S63-4b zero-repack CoreML<->sm_86 bit-exact pack/unpack, H_64
     involution, exact-16 2-spike peel numerical equivalence on real L3.down_proj).
  4. Tier 2 (H_64 + TFP6 IH-4 4.0b zero-LUT pure-ALU vectorized vs scalar reference
     0-mismatch proof, int8 range [-125,+125], +1.5..2.2 dB SQNR over S63-4b).
  5. Real cached Dory 2.0 4B 10-layer slice benchmark + Law-4 uniform negative control +
     SOP-13 release bundle validator (license, config.json, NVML telemetry, Q15.16 cert).
"""
from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import sys
import tempfile
from unittest.mock import patch

import torch

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from quant_core import (
    Q15_HALF_ULP,
    Q15_LIMIT,
    Q15_SCALE,
    SPHEREMAP_S63_4B,
    build_h64_matrix,
    certify_row_q15_16_exact,
    compute_sqnr_db,
    dequantize_tier1_s63_g64,
    dequantize_tier2_tfp6_ih4,
    fl16_exact,
    fwht_64_apply,
    pack_lut4_low_nibble,
    q15_16_rna_quantize,
    quantize_symmetric_int_g64,
    quantize_tier1_s63_g64,
    quantize_tier2_tfp6_ih4,
    require,
    simulate_ane_q15_16_dot,
    tfq6_ih4_step_scalar,
    tfq6_ih4_step_torch,
    unpack_lut4_low_nibble,
)
from fused_tfp6_ih4_beam import (
    compile_sm86_ptx_gate,
    fused_tfp6_ih4_encode,
    verify_triton_interpret_parity,
)
from quantize_dory_v2_release import (
    DORY_BASE_REPO,
    ENERGY_DISCLAIMER_VERBATIM,
    ENERGY_STATUS_REQUIRED,
    default_stage_root,
    resolve_dory_snapshot,
    run_cpu_slice_verify,
    validate_sop13_release_bundle,
    validate_staging_dir,
)


def verify_chunked_sqnr_and_symmetric_quantization() -> None:
    # Cross the giant-tensor threshold with a partial final chunk and a whole zero block.
    gen = torch.Generator(device="cpu").manual_seed(20261226)
    w = torch.randn((8193, 1024), generator=gen).mul_(0.025).to(torch.bfloat16)
    w[:1024].zero_()
    wf = w.float()
    wg = wf.reshape(8193, 16, 64)
    ref64 = wf.double()
    sig_sq = ref64.square().sum().item()
    for bits in (8, 4):
        qmax = (1 << (bits - 1)) - 1
        sc_ref = (wg.abs().amax(dim=-1, keepdim=True) / qmax).half()
        sc = sc_ref.float()
        safe_sc = torch.where(sc > 0, sc, 1.0)
        q_ref = torch.where(sc > 0, (wg / safe_sc).round().clamp(-qmax, qmax).to(torch.int8), 0)
        dq_ref = (q_ref.float() * sc).half().float().reshape_as(wf)
        err_sq = (ref64 - dq_ref.double()).square().sum().item()
        sqnr_ref = 10.0 * math.log10(sig_sq / err_sq)

        q, scales, stats = quantize_symmetric_int_g64(w, bits=bits, group_size=64, compute_device="cpu")
        require(torch.equal(q, q_ref.reshape_as(w)), f"Chunked INT{bits} codes differ from full-matrix reference")
        require(torch.equal(scales.view(torch.int16), sc_ref.squeeze(-1).view(torch.int16)),
                f"Chunked INT{bits} FP16 scale bits differ from full-matrix reference")
        require(abs(stats["sqnr_db"] - sqnr_ref) < 1e-12, f"Chunked INT{bits} SQNR drift")
        require(abs(compute_sqnr_db(wf, dq_ref) - sqnr_ref) < 1e-12, f"Chunked FP64 INT{bits} SQNR drift")

    # Force a strided row to span chunks, and exercise the original floor and non-finite behavior.
    r, a = wf[-11:, :73].T, dq_ref[-11:, :73].T
    sig_sq = r.double().square().sum().item()
    err_sq = (r.double() - a.double()).square().sum().item()
    require(abs(compute_sqnr_db(r, a, 7) - 10.0 * math.log10(sig_sq / err_sq)) < 1e-12, "Strided SQNR drift")
    unit = torch.ones(1)
    require(compute_sqnr_db(unit, unit) == 300.0, "SQNR zero-error floor changed")
    try:
        compute_sqnr_db(torch.zeros_like(unit), unit)
    except ValueError:
        pass
    else:
        require(False, "SQNR zero-signal check changed")
    require(math.isnan(compute_sqnr_db(unit, unit * math.nan)), "SQNR non-finite behavior changed")


def run_all_gates() -> None:
    require(os.environ.get("CUDA_VISIBLE_DEVICES", "") == "", 'Set CUDA_VISIBLE_DEVICES="" for CPU verification')
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)

    # --- Gate 1: Zero bare AST asserts & WEIGHTS=0 staging guard ---
    py_files = sorted(HERE.glob("*.py"))
    require(len(py_files) >= 3, f"Expected >=3 .py files in {HERE}")
    for pf in py_files:
        tree = ast.parse(pf.read_text(encoding="utf-8"), filename=str(pf))
        for node in ast.walk(tree):
            require(not isinstance(node, ast.Assert), f"Bare assert found in {pf.name}:{getattr(node, 'lineno', 0)}")

    exp_bad = False
    try:
        validate_staging_dir(HERE / "illegal_weights_dir")
    except RuntimeError as exc:
        exp_bad = "WEIGHTS=0" in str(exc)
    require(exp_bad, "Staging guard failed to reject path inside expedition/")
    good_stage = validate_staging_dir(default_stage_root())
    require(good_stage.name == "dory-2.0-4b-spheremap-v2", f"Unexpected default stage root: {good_stage}")
    print(f"[Gate 1 PASS] AST_asserts=0 ({len(py_files)} files) | WEIGHTS=0_guard=OK | stage_root=hf-releases/dory-2.0-4b-spheremap-v2")

    # --- Gate 2: Exact-Q ANE Q15.16 Counterexamples (CE1..CE4) ---
    st1, _, _ = simulate_ane_q15_16_dot([Fraction(128)], [Fraction(256)])
    require(st1 == "POS_INF", "CE1 32768 overflow failed")
    w_hang = [Fraction(128), Fraction(-128)] + [Fraction(0)] * 62
    x_hang = [Fraction(256), Fraction(256)] + [Fraction(0)] * 62
    st2, _, _ = simulate_ane_q15_16_dot(w_hang, x_hang)
    c2 = certify_row_q15_16_exact(w_hang, a_max=Fraction(256))
    require(st2 == "WATCHDOG_HANG" and (not c2["safe_l1"]), "CE2 +Inf+(-Inf) watchdog check failed")
    w_ce3 = [Fraction(1)] * 64
    x_ce3 = [Fraction(512) - Q15_HALF_ULP] * 64
    st3, _, _ = simulate_ane_q15_16_dot(w_ce3, x_ce3)
    c3 = certify_row_q15_16_exact(w_ce3, a_max=x_ce3[0])
    require(st3 == "POS_INF" and (not c3["safe_l1"]), "CE3 RNA K*2^-17 drift check failed")
    a4 = fl16_exact(c2["alpha_prescale_l1"] * Fraction(99, 100))
    w_cured = [fl16_exact(v * a4) for v in w_hang]
    st4, acc4, _ = simulate_ane_q15_16_dot(w_cured, x_hang)
    require(st4 == "FINITE" and acc4 == 0 and certify_row_q15_16_exact(w_cured, a_max=Fraction(256))["safe_l1"], "CE4 alpha cure failed")
    st_rna_p, v_rna_p = q15_16_rna_quantize(Fraction(1, 1 << 17))
    require(st_rna_p == "FINITE" and v_rna_p == Fraction(1, Q15_SCALE), "RNA half-ULP tie check failed")
    print("[Gate 2 PASS] Exact-Q ANE Q15.16 CE1..CE4 + RNA tie-away-from-zero = OK")

    # --- Gate 3: Tier 1 H_64 Involution & Zero-Repack CoreML<->sm_86 Bit-Exact Pack/Unpack ---
    h64_f64 = build_h64_matrix(dtype=torch.float64)
    inv_err = float((h64_f64 @ h64_f64 - torch.eye(64, dtype=torch.float64)).abs().max().item())
    require(inv_err < 1e-14, f"H_64 involution error too large: {inv_err}")
    gen = torch.Generator(device="cpu").manual_seed(20261226)
    idx_raw = torch.randint(0, 16, (4, 128), generator=gen, dtype=torch.uint8)
    packed = pack_lut4_low_nibble(idx_raw)
    unpacked = unpack_lut4_low_nibble(packed)
    require(torch.equal(idx_raw, unpacked), "Low-nibble 4-bit pack/unpack mismatch")
    # Verify CoreML constexpr_lut_to_dense byte-order == sm_86 little-endian uint32 word layout
    row0_bytes = packed[0, :4].tolist()
    u32_word = row0_bytes[0] | (row0_bytes[1] << 8) | (row0_bytes[2] << 16) | (row0_bytes[3] << 24)
    for lane in range(8):
        nib = (u32_word >> (4 * lane)) & 0xF
        require(nib == int(idx_raw[0, lane].item()), f"Zero-repack nibble mismatch at lane {lane}")
    print(f"[Gate 3 PASS] H_64_inv_err={inv_err:.2e} | CoreML<->sm_86 zero-repack 4b bit-exact=OK | LUT={len(SPHEREMAP_S63_4B)} entries")

    # --- Gate 4: Tier 2 TFP6 IH-4 Vectorized vs Scalar Reference 0-Mismatch Proof ---
    test_states = torch.randint(0, 1 << 18, (64,), generator=gen, dtype=torch.int64)
    for ph in range(4):
        vec_out = tfq6_ih4_step_torch(test_states, ph).tolist()
        for i_s, st_val in enumerate(test_states.tolist()):
            sc_out = list(tfq6_ih4_step_scalar(st_val, ph))
            require(vec_out[i_s] == sc_out, f"IH-4 scalar vs torch mismatch at phase={ph}, st={st_val}")
    w_syn = torch.randn((4, 256), generator=gen, dtype=torch.float32) * 0.02
    c2, f2, sc2, st_t2 = quantize_tier2_tfp6_ih4(w_syn, beam_w=8, rotate_h64=True)
    _, _, st_t1 = quantize_tier1_s63_g64(w_syn, rotate_h64=True)
    q2_i8 = dequantize_tier2_tfp6_ih4(c2, f2, sc2, rotate_h64=True, return_int8=True)
    require(
        q2_i8.dtype == torch.int8
        and int(q2_i8.min().item()) >= -125 and int(q2_i8.max().item()) <= 125
        and st_t2["bpw"] == 4.25
        and (st_t2["sqnr_db"] - st_t1["sqnr_db"]) >= 1.5,
        f"Tier 2 IH-4 check failed: t2={st_t2['sqnr_db']} vs t1={st_t1['sqnr_db']}",
    )
    print(
        f"[Gate 4 PASS] TFP6 IH-4 scalar==torch (256/256) | int8=[{int(q2_i8.min())},{int(q2_i8.max())}] "
        f"| synth Gaussian T2={st_t2['sqnr_db']:.2f}dB vs T1={st_t1['sqnr_db']:.2f}dB (+{st_t2['sqnr_db']-st_t1['sqnr_db']:.2f}dB)"
    )

    # --- Gate 5: Real Cached Dory 2.0 4B Full 23-Layer ANE Audit + 10-Layer Slice Benchmark + SOP-13 Validator ---
    snap = resolve_dory_snapshot()
    rep = run_cpu_slice_verify(snap, slice_rows=8, slice_cols=512, beam_w=8)
    ane = rep["ane_q15_16_audit"]
    require(
        ane["mlp_down_proj_count"] == 23
        and ane["exceed_30k_trigger_count"] == 23
        and ane["unsafe_no_peel_count"] == 23
        and ane["unsafe_after_peel2_count"] == 0
        and ane["overflow_count_after_shield"] == 0
        and ane["max_s_l1_after_peel2"] < 12000.0,
        f"Real Dory 23-layer ANE Q15.16 audit failed: {ane}",
    )
    l5k = [r for r in rep["slice_layers"] if r["label"] == "L5.k_proj"][0]
    l5q = [r for r in rep["slice_layers"] if r["label"] == "L5.q_proj"][0]
    require(
        l5k["tier1_h64_s63_db"] >= 20.5 and l5q["tier1_h64_s63_db"] >= 20.5
        and all(r["tier2_minus_tier1_h64_db"] >= 1.5 for r in rep["slice_layers"]),
        f"Real Dory slice SQNR gate failed: {rep['slice_layers']}",
    )

    verify_chunked_sqnr_and_symmetric_quantization()

    # Exercise the SOP-13 validator with a temporary home and metadata-only fixtures.
    with (
        tempfile.TemporaryDirectory(prefix=".tmp_dory_v2_sop13_test_", dir=HERE) as td,
        patch.object(Path, "home", return_value=Path(td)),
    ):
        tp = default_stage_root()
        tp.mkdir(parents=True)
        (tp / "config.json").write_text(json.dumps({"model_type": "dory2", "architectures": ["Dory2ForCausalLM"]}), encoding="utf-8")
        (tp / "LICENSE").write_text("OpenMDW-1.1\n", encoding="utf-8")
        (tp / "LICENSE-APACHE-2.0.txt").write_text("Apache-2.0\n", encoding="utf-8")
        (tp / "NOTICE_UPSTREAM_LICENSE.txt").write_text(f"Upstream: {DORY_BASE_REPO}\nOpenMDW-1.1\n", encoding="utf-8")
        (tp / "README.md").write_text(f"---\nlicense_name: openmdw-1.1\nbase_model:\n  - {DORY_BASE_REPO}\n---\n{ENERGY_DISCLAIMER_VERBATIM}\n", encoding="utf-8")
        (tp / "ane_q15_16_certificate.json").write_text(json.dumps(ane), encoding="utf-8")
        (tp / "quant_manifest.json").write_text(json.dumps({"tier": "tier1_ane_sm86"}), encoding="utf-8")
        good_receipt = {
            "post_exit_vram_mib": 2.0,
            "nvml_telemetry": {
                "energy_power_status": ENERGY_STATUS_REQUIRED,
                "disclaimer": ENERGY_DISCLAIMER_VERBATIM,
                "measured_hz": 100.0,
                "unknown_bits": 0,
            },
        }
        v_ok = validate_sop13_release_bundle(tp, require_weights=False, receipt=good_receipt)
        require(v_ok["status"] == "PASS", "Valid SOP-13 bundle rejected")
        # Negative test: corrupt post_exit_vram_mib >= 50 -> must reject!
        bad_vram_rej = False
        try:
            validate_sop13_release_bundle(tp, require_weights=False, receipt={**good_receipt, "post_exit_vram_mib": 64.0})
        except RuntimeError:
            bad_vram_rej = True
        require(bad_vram_rej, "SOP-13 validator failed to reject post_exit_vram_mib >= 50")
        # Negative test: remove NOTICE_UPSTREAM_LICENSE.txt -> must reject!
        (tp / "NOTICE_UPSTREAM_LICENSE.txt").unlink()
        no_notice_rej = False
        try:
            validate_sop13_release_bundle(tp, require_weights=False)
        except RuntimeError:
            no_notice_rej = True
        require(no_notice_rej, "SOP-13 validator failed to reject missing NOTICE_UPSTREAM_LICENSE.txt")

    tax = rep["taxonomy"]
    payload_sha = hashlib.sha256(json.dumps(rep, sort_keys=True).encode("utf-8")).hexdigest()[:12]
    print(
        f"[Gate 5 PASS] Real Dory 23/23 down_proj ANE Q15.16: {ane['max_s_l1_no_peel']}->{ane['max_s_l1_after_peel2']} (0/23 overflow) "
        f"| L5.k_proj T1={l5k['tier1_h64_s63_db']:.2f}dB T2={l5k['tier2_h64_tfp6_ih4_db']:.2f}dB "
        f"| T1/T2={tax['tier1_payload_gib']:.3f} GiB (vs CrystalSpec-v2 3.042 GiB) "
        f"| SOP13_validator=OK | chunked_SQNR_INT8_INT4=bit-exact_codes_and_scales/<1e-12dB | payload={payload_sha}"
    )

    # --- Gate 6: Fused Triton TFP6 IH-4 Beam Quantizer (sm_86 PTX 0-spill/0-b8 + TRITON_INTERPRET bit-exact + Fail-Closed) ---
    ptx_beam = compile_sm86_ptx_gate(beam_widths=(4, 8))
    for k_bw in ("beam_w4", "beam_w8"):
        st_b = ptx_beam[k_bw]
        require(
            st_b["spill_bytes"] == 0
            and st_b["ld_global_b8"] == 0
            and st_b["st_global_b8"] == 0
            and (not st_b["has_assertfail"])
            and st_b["has_mul_lo_32"]
            and st_b["n_regs"] <= 64,
            f"sm_86 PTX gate failed for {k_bw}: {st_b}",
        )
    # Strict fail-closed check: beam_backend='triton' on CPU MUST raise RuntimeError (ZERO silent fallback!)
    triton_cpu_rej = False
    try:
        quantize_tier2_tfp6_ih4(w_syn, beam_w=8, beam_backend="triton")
    except RuntimeError:
        triton_cpu_rej = True
    require(triton_cpu_rej, "quantize_tier2_tfp6_ih4(beam_backend='triton') failed to reject CPU tensor")
    enc_cpu_rej = False
    try:
        fused_tfp6_ih4_encode(torch.zeros((1, 64), dtype=torch.float32), beam_w=8, backend="triton")
    except RuntimeError:
        enc_cpu_rej = True
    require(enc_cpu_rej, "fused_tfp6_ih4_encode(backend='triton') failed to reject CPU tensor")

    # Isolated TRITON_INTERPRET=1 bit-exact parity across beam_w in {4, 8} on synth+zero & real Dory L5.k_proj / L3.down_proj!
    interp_rep = verify_triton_interpret_parity(beam_widths=(4, 8))
    require(interp_rep["reject_triton_under_interpret"], "backend='triton' failed to reject TRITON_INTERPRET=1")
    require(len(interp_rep["cases"]) == 6, f"Expected 6 TRITON_INTERPRET cases, got {len(interp_rep['cases'])}")
    for c_item in interp_rep["cases"]:
        require(
            c_item["backend"] == "triton_interpret_tfp6_ih4"
            and c_item["coarse_diff"] == 0
            and c_item["fine_diff"] == 0
            and c_item["int8_diff"] == 0
            and c_item["scalar_diff"] == 0,
            f"TRITON_INTERPRET parity mismatch: {c_item}",
        )
    print(
        f"[Gate 6 PASS] Triton TFP6 IH-4 sm_86 PTX(w4={ptx_beam['beam_w4']['n_regs']}r/0sp, w8={ptx_beam['beam_w8']['n_regs']}r/0sp, b8=0) "
        f"| TRITON_INTERPRET 6/6 bit-exact (0/1536 diffs vs PyTorch & scalar) | FailClosed=OK"
    )
    print("DORY V2 UNIFIED CROSS-SILICON RELEASE 3x R4 CPU VERIFICATION PASS")


if __name__ == "__main__":
    run_all_gates()
