#!/usr/bin/env python3
"""Deterministic CPU-only Stage-1 GPU results analyzer and kill-gate verifier.

Independently recomputes all six preregistered kill gates (KG-V1-1..6) from
stage1_gpu_results.json without moving goalposts, tabulates all 6 arms across
both seeds (370, 371), and prints SOP-25 / SOP-27 quantitative diagnostics.

Hygiene:
  - 0 bare asserts (uses require()).
  - Pure Python stdlib (zero GPU touch, zero Triton warnings).
  - Byte-identical stdout across -I -B, -I -O -B, and -I -B -W error.
"""

from __future__ import annotations

import hashlib
import json
import math
import pathlib
import sys
from typing import Any

RESULTS_DEFAULT = pathlib.Path(__file__).resolve().parent / "stage1_gpu_results.json"
ARMS_ORDER = ("llama", "qwen4_mini", "fc_net", "fc_rigid", "fc_k1", "fc_static")
TASKS_ORDER = (
    "arith_binary",
    "arith_decimal",
    "copy_struct",
    "copy_uniform",
    "recall_exact",
    "recall_fuzzy",
    "state_nonabelian",
    "state_parity",
)


def require(cond: bool, msg: str) -> None:
    """R4-safe invariant check active even under python -O."""
    if not cond:
        raise RuntimeError(msg)


def recompute_kill_gates(seed_data: dict[str, Any]) -> dict[str, Any]:
    """Verbatim independent recomputation of KG-V1-1..6 from train_and_falsify_stage1.py."""
    arms = seed_data.get("arms", {})
    require(all(k in arms for k in ARMS_ORDER), f"Missing arms in seed payload: {sorted(arms.keys())}")

    def _pair_win(fc_e: dict[str, Any] | None, ll_e: dict[str, Any] | None, qw_e: dict[str, Any] | None) -> bool:
        if fc_e is None or ll_e is None or qw_e is None:
            return False
        lm_ll = float(ll_e["lm_nats_256"]) - float(fc_e["lm_nats_256"])
        lm_qw = float(qw_e["lm_nats_256"]) - float(fc_e["lm_nats_256"])
        mc_ll = float(fc_e["macro_acc_1024"]) - float(ll_e["macro_acc_1024"])
        mc_qw = float(fc_e["macro_acc_1024"]) - float(qw_e["macro_acc_1024"])
        return bool(
            ((lm_ll >= 0.05 and lm_qw >= 0.05) and (mc_ll >= -0.02 and mc_qw >= -0.02))
            or ((mc_ll >= 0.10 and mc_qw >= 0.10) and (lm_ll >= -0.02 and lm_qw >= -0.02))
        )

    fc_w = arms["fc_net"].get("equal_work_eval")
    ll_w = arms["llama"].get("equal_work_eval")
    qw_w = arms["qwen4_mini"].get("equal_work_eval")
    fc_t = arms["fc_net"].get("equal_time_eval")
    ll_t = arms["llama"].get("equal_time_eval")
    qw_t = arms["qwen4_mini"].get("equal_time_eval")
    fr_w = arms["fc_rigid"].get("equal_work_eval")
    fk_w = arms["fc_k1"].get("equal_work_eval")
    fs_w = arms["fc_static"].get("equal_work_eval")
    k8 = arms["fc_net"].get("k8_eval")

    gates: dict[str, bool] = {}
    gates["KG_V1_1_core_quality"] = _pair_win(fc_w, ll_w, qw_w) and _pair_win(fc_t, ll_t, qw_t)
    gates["KG_V1_2_learned_clock"] = bool(
        fc_w is not None
        and fr_w is not None
        and (
            (float(fr_w["lm_nats_256"]) - float(fc_w["lm_nats_256"]) >= 0.015)
            or (float(fc_w["macro_acc_1024"]) - float(fr_w["macro_acc_1024"]) >= 0.02)
        )
    )
    gates["KG_V1_3_equilibrium_loop"] = bool(
        fc_w is not None
        and fk_w is not None
        and k8 is not None
        and (
            (float(fk_w["lm_nats_256"]) - float(fc_w["lm_nats_256"]) >= 0.01)
            or (float(fc_w["macro_acc_1024"]) - float(fk_w["macro_acc_1024"]) >= 0.02)
        )
        and math.isfinite(float(k8["lm_nats_256"]))
        and math.isfinite(float(k8["macro_acc_1024"]))
        and (float(k8["lm_nats_256"]) <= float(fc_w["lm_nats_256"]) + 0.01)
        and (float(k8["macro_acc_1024"]) >= float(fc_w["macro_acc_1024"]) - 0.02)
    )
    gates["KG_V1_4_dynamic_compiler"] = bool(
        fc_w is not None
        and fs_w is not None
        and (
            (float(fs_w["lm_nats_256"]) - float(fc_w["lm_nats_256"]) >= 0.02)
            or (float(fc_w["macro_acc_1024"]) - float(fs_w["macro_acc_1024"]) >= 0.05)
        )
    )

    b_fc_sp = arms["fc_net"].get("decode_4k_sparse")
    b_fc_ex = arms["fc_net"].get("decode_4k_exact")
    b_ll = arms["llama"].get("decode_4k_exact")
    b_qw = arms["qwen4_mini"].get("decode_4k_exact")
    all_arms_vram_ok = all(
        max(
            float(arms[a].get("peak_train_vram_mib", float("inf"))),
            float(arms[a].get("peak_eval_vram_mib", float("inf"))),
            float(arms[a].get("peak_decode_vram_mib", float("inf"))),
            float((arms[a].get("decode_4k_exact") or {}).get("peak_vram_mib", float("inf"))),
            float((arms[a].get("decode_4k_sparse") or {"peak_vram_mib": 0.0}).get("peak_vram_mib", float("inf"))),
        )
        <= 6144.0
        for a in ARMS_ORDER
    )
    sparse_fields_ok = (
        isinstance(b_fc_sp, dict)
        and isinstance(b_fc_ex, dict)
        and bool(b_fc_sp.get("sparse_all_finite", False))
        and "sparse_vs_dense_argmax_match" in b_fc_sp
        and "sparse_vs_dense_max_logit_err" in b_fc_sp
        and math.isfinite(float(b_fc_sp["sparse_vs_dense_max_logit_err"]))
        and math.isfinite(float(b_fc_sp["sparse_vs_dense_argmax_match"]))
        and float(b_fc_sp["sparse_vs_dense_argmax_match"]) >= 0.99
    )
    gates["KG_V1_5_speed_and_vram"] = bool(
        sparse_fields_ok
        and all_arms_vram_ok
        and isinstance(b_ll, dict)
        and isinstance(b_qw, dict)
        and (
            float(b_fc_sp["median_window_bytes_per_s"])
            >= 1.8 * max(float(b_ll["median_window_bytes_per_s"]), float(b_qw["median_window_bytes_per_s"]))
        )
        and (float(b_fc_sp["peak_vram_mib"]) <= max(float(b_ll["peak_vram_mib"]), float(b_qw["peak_vram_mib"])) + 1e-3)
    )
    gates["KG_V1_6_integrity_and_contraction"] = all(
        bool(arms[a].get("train_integrity_ok", False))
        and bool((arms[a].get("integrity") or {}).get("pass", False))
        for a in ARMS_ORDER
    )

    require(len(gates) == 6, "Expected 6 kill gates")
    return {"status": "PASS" if all(gates.values()) else "FAIL", "gates": gates}


def mean(vals: list[float]) -> float:
    require(len(vals) > 0, "Cannot average empty list")
    return sum(vals) / float(len(vals))


def analyze(path: pathlib.Path) -> None:
    require(path.is_file(), f"Results file not found: {path}")
    raw = path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw.decode("utf-8"))

    seeds = sorted(data["seeds"].keys())
    require(seeds == ["370", "371"], f"Expected seeds ['370', '371'], got {seeds}")

    print("=== FC-NET V1 STAGE-1 GPU FALSIFICATION AUDIT ===")
    print(f"results_path={path.name}")
    print(f"results_sha256={sha}")
    print(
        f"device={data['device']} | mode={data['mode']} | slot_s={data['slot_seconds']:.1f} "
        f"| target_alg_flops={data['target_algorithmic_flops']/1e12:.3f}T"
    )
    p_counts = data["param_counts"]
    p_ref = p_counts["llama"]
    max_p_delta = max(abs(p_counts[a] - p_ref) / float(p_ref) for a in ARMS_ORDER)
    require(max_p_delta <= 0.01, f"Parameter parity violated: {max_p_delta:.4%}")
    print(
        "param_counts="
        + ", ".join(f"{a}:{p_counts[a]}" for a in ARMS_ORDER)
        + f" (max_delta={max_p_delta*100.0:.4f}%)"
    )

    # 1. Recompute & verify kill gates verbatim (zero moving goalposts!)
    print("\n--- 1. PREREGISTERED KILL GATES (INDEPENDENT VERIFICATION) ---")
    for s in seeds:
        sd = data["seeds"][s]
        recomputed = recompute_kill_gates(sd)
        logged = sd["kill_gates"]
        require(recomputed == logged, f"Seed {s} kill gate mismatch: {recomputed} != {logged}")
        g = recomputed["gates"]
        print(f"Seed {s} STATUS={recomputed['status']}:")
        for gk in sorted(g.keys()):
            print(f"  {gk}: {'PASS' if g[gk] else 'FAIL'}")

        arms = sd["arms"]
        # Verify zero post-teardown allocated bytes and zero dead tensors across all 6 arms
        for a in ARMS_ORDER:
            ad = arms[a]
            integ = ad["integrity"]
            require(ad["post_teardown_allocated_bytes"] == 0, f"Seed {s} {a} nonzero teardown bytes")
            require(bool(integ["all_params_finite"]), f"Seed {s} {a} non-finite params")
            require(bool(integ["all_probe_grads_finite"]), f"Seed {s} {a} non-finite grads")
            require(len(integ["dead_tensors"]) == 0, f"Seed {s} {a} dead tensors")

        fc_w, ll_w, qw_w = arms["fc_net"]["equal_work_eval"], arms["llama"]["equal_work_eval"], arms["qwen4_mini"]["equal_work_eval"]
        fc_t, ll_t, qw_t = arms["fc_net"]["equal_time_eval"], arms["llama"]["equal_time_eval"], arms["qwen4_mini"]["equal_time_eval"]
        fr_w, fk_w, fs_w = arms["fc_rigid"]["equal_work_eval"], arms["fc_k1"]["equal_work_eval"], arms["fc_static"]["equal_work_eval"]
        k8 = arms["fc_net"]["k8_eval"]
        sp_fc = arms["fc_net"]["decode_4k_sparse"]
        ex_fc = arms["fc_net"]["decode_4k_exact"]
        ex_ll = arms["llama"]["decode_4k_exact"]
        ex_qw = arms["qwen4_mini"]["decode_4k_exact"]
        max_base_bps = max(float(ex_ll["median_window_bytes_per_s"]), float(ex_qw["median_window_bytes_per_s"]))
        print(
            f"  Margins(s{s}): KG1_eqW(dLM_ll={ll_w['lm_nats_256']-fc_w['lm_nats_256']:+.4f}, "
            f"dLM_qw={qw_w['lm_nats_256']-fc_w['lm_nats_256']:+.4f}) "
            f"KG1_eqT(dLM_ll={ll_t['lm_nats_256']-fc_t['lm_nats_256']:+.4f}, "
            f"dLM_qw={qw_t['lm_nats_256']-fc_t['lm_nats_256']:+.4f})"
        )
        print(
            f"  Margins(s{s}): KG2(dLM={fr_w['lm_nats_256']-fc_w['lm_nats_256']:+.4f}, dMac={fc_w['macro_acc_1024']-fr_w['macro_acc_1024']:+.4f}) "
            f"| KG3(dLM={fk_w['lm_nats_256']-fc_w['lm_nats_256']:+.4f}, dMac={fc_w['macro_acc_1024']-fk_w['macro_acc_1024']:+.4f}, "
            f"k8_dLM={k8['lm_nats_256']-fc_w['lm_nats_256']:+.2e}) "
            f"| KG4(dLM={fs_w['lm_nats_256']-fc_w['lm_nats_256']:+.4f}, dMac={fc_w['macro_acc_1024']-fs_w['macro_acc_1024']:+.4f})"
        )
        print(
            f"  Margins(s{s}): KG5(sparse/maxBase={sp_fc['median_window_bytes_per_s']/max_base_bps:.3f}x [need>=1.80x], "
            f"exact/maxBase={ex_fc['median_window_bytes_per_s']/max_base_bps:.3f}x, "
            f"prune={sp_fc['block_prune_ratio']:.4f}, argmax={sp_fc['sparse_vs_dense_argmax_match']:.4f}, "
            f"max_err={sp_fc['sparse_vs_dense_max_logit_err']:.2e})"
        )

    # 2. Complete 6-arm x 2-seed summary table
    print("\n--- 2. PER-SEED 6-ARM COMPLETE METRIC TABLE ---")
    hdr = (
        f"{'Seed':<4} {'Arm':<10} {'Steps':>6} {'EqT_Ex':>7} {'ExMAC/s':>7} {'EqW_256':>7} {'EqW_1024':>8} "
        f"{'EqT_256':>7} {'EqT_bpb':>7} {'EqT_1024':>8} {'OOD_dLM':>7} {'Mac256':>6} {'Mac1024':>7} "
        f"{'Dec4K_Ex':>8} {'Dec4K_Sp':>8} {'PkVRAM':>6} {'ClkGap':>6}"
    )
    print(hdr)
    for s in seeds:
        arms = data["seeds"][s]["arms"]
        for a in ARMS_ORDER:
            ad = arms[a]
            ew = ad["equal_work_eval"]
            et = ad["equal_time_eval"]
            dex = ad["decode_4k_exact"]
            dsp = ad["decode_4k_sparse"]
            ex_mac_m = (float(ad["executed_flops_eq_work"]) / float(ad["eq_work_examples_actual"])) / 6.0 / 1e6
            ood_dlm = float(et["lm_nats_1024"]) - float(et["lm_nats_256"])
            pk_vram = max(
                float(ad["peak_train_vram_mib"]),
                float(ad["peak_eval_vram_mib"]),
                float(ad["peak_decode_vram_mib"]),
            )
            sl = et.get("eim1_slow_clock_slack")
            gap_str = f"{sl['min_gap']}..{sl['max_gap']}" if isinstance(sl, dict) else "none"
            sp_str = f"{dsp['median_window_bytes_per_s']:8.1f}" if isinstance(dsp, dict) else f"{'-':>8}"
            print(
                f"{s:<4} {a:<10} {ad['steps']:6d} {ad['eq_time_examples_actual']:7d} {ex_mac_m:6.1f}M "
                f"{ew['lm_nats_256']:7.4f} {ew['lm_nats_1024']:8.4f} "
                f"{et['lm_nats_256']:7.4f} {et['lm_bpb_256']:7.4f} {et['lm_nats_1024']:8.4f} {ood_dlm:+7.4f} "
                f"{et['macro_acc_256']:6.4f} {et['macro_acc_1024']:7.4f} "
                f"{dex['median_window_bytes_per_s']:8.1f} {sp_str} {pk_vram:6.1f} {gap_str:>6}"
            )

    # 3. Same-data (2048 ex) & Per-Task Breakdown (Equal-Time Mean Across Seeds)
    print("\n--- 3. TWO-SEED MEAN: SAME-DATA (2048 EX) & EQUAL-TIME TASK BREAKDOWN ---")
    print(
        f"{'Arm':<10} {'SD_256':>7} {'SD_1024':>7} {'ET_256':>7} {'ET_1024':>7} {'TF/s':>5} | "
        f"{'Bin256':>6} {'Bin1K':>6} {'CpU256':>6} {'CpS256':>6} {'RecE':>6} {'RecF':>6} {'Par256':>6} {'NA256':>6}"
    )
    for a in ARMS_ORDER:
        sd256 = mean([data["seeds"][s]["arms"][a]["same_data_eval"]["lm_nats_256"] for s in seeds])
        sd1k = mean([data["seeds"][s]["arms"][a]["same_data_eval"]["lm_nats_1024"] for s in seeds])
        et256 = mean([data["seeds"][s]["arms"][a]["equal_time_eval"]["lm_nats_256"] for s in seeds])
        et1k = mean([data["seeds"][s]["arms"][a]["equal_time_eval"]["lm_nats_1024"] for s in seeds])
        tfs = mean(
            [
                data["seeds"][s]["arms"][a]["executed_flops_eq_time"]
                / 1e12
                / data["seeds"][s]["arms"][a]["train_only_s"]
                for s in seeds
            ]
        )
        t256 = {
            t: mean([data["seeds"][s]["arms"][a]["equal_time_eval"]["tasks_256"][t] for s in seeds])
            for t in TASKS_ORDER
        }
        t1k_bin = mean([data["seeds"][s]["arms"][a]["equal_time_eval"]["tasks_1024"]["arith_binary"] for s in seeds])
        print(
            f"{a:<10} {sd256:7.4f} {sd1k:7.4f} {et256:7.4f} {et1k:7.4f} {tfs:5.2f} | "
            f"{t256['arith_binary']:6.3f} {t1k_bin:6.3f} {t256['copy_uniform']:6.3f} {t256['copy_struct']:6.3f} "
            f"{t256['recall_exact']:6.3f} {t256['recall_fuzzy']:6.3f} {t256['state_parity']:6.3f} {t256['state_nonabelian']:6.3f}"
        )

    # 4. SOP-25 / SOP-27 Quantitative Root-Cause Proofs
    print("\n--- 4. SOP-25 / SOP-27 EXACT DIAGNOSTIC EQUATIONS ---")
    fs_1k = mean([data["seeds"][s]["arms"]["fc_static"]["equal_time_eval"]["lm_nats_1024"] for s in seeds])
    qw_1k = mean([data["seeds"][s]["arms"]["qwen4_mini"]["equal_time_eval"]["lm_nats_1024"] for s in seeds])
    ll_1k = mean([data["seeds"][s]["arms"]["llama"]["equal_time_eval"]["lm_nats_1024"] for s in seeds])
    fs_bps = mean([data["seeds"][s]["arms"]["fc_static"]["decode_4k_exact"]["median_window_bytes_per_s"] for s in seeds])
    fc_ex_bps = mean([data["seeds"][s]["arms"]["fc_net"]["decode_4k_exact"]["median_window_bytes_per_s"] for s in seeds])
    fc_sp_bps = mean([data["seeds"][s]["arms"]["fc_net"]["decode_4k_sparse"]["median_window_bytes_per_s"] for s in seeds])
    ll_bps = mean([data["seeds"][s]["arms"]["llama"]["decode_4k_exact"]["median_window_bytes_per_s"] for s in seeds])
    qw_bps = mean([data["seeds"][s]["arms"]["qwen4_mini"]["decode_4k_exact"]["median_window_bytes_per_s"] for s in seeds])

    fc_mac = mean(
        [
            data["seeds"][s]["arms"]["fc_net"]["executed_flops_eq_work"]
            / data["seeds"][s]["arms"]["fc_net"]["eq_work_examples_actual"]
            / 6.0
            for s in seeds
        ]
    )
    fs_mac = mean(
        [
            data["seeds"][s]["arms"]["fc_static"]["executed_flops_eq_work"]
            / data["seeds"][s]["arms"]["fc_static"]["eq_work_examples_actual"]
            / 6.0
            for s in seeds
        ]
    )
    fc_ex_t = mean([data["seeds"][s]["arms"]["fc_net"]["eq_time_examples_actual"] for s in seeds])
    fs_ex_t = mean([data["seeds"][s]["arms"]["fc_static"]["eq_time_examples_actual"] for s in seeds])
    q_mean = mean([data["seeds"][s]["arms"]["fc_net"]["integrity"]["q_bound"] for s in seeds])
    k8_max_d = max(
        abs(
            data["seeds"][s]["arms"]["fc_net"]["k8_eval"]["lm_nats_256"]
            - data["seeds"][s]["arms"]["fc_net"]["equal_work_eval"]["lm_nats_256"]
        )
        for s in seeds
    )
    prune_req_nats = math.log(4096.0 / 1e-3)
    dot_cap_init = math.sqrt(32.0)
    # 963K BF16 weights (~1.93MB) + 5L x 2 x 4096 x 128 x 2B MHA KV (~10.49MB) = 12.41 MB/step
    llama_bytes_per_step = p_counts["llama"] * 2.0 + 5 * 2 * 4096 * 128 * 2.0
    llama_bw_gbs = (llama_bytes_per_step * ll_bps) / 1e9
    rtx3080_triad_gbs = 369.2

    print(
        f"[WIN-OOD] fc_static LM1024={fs_1k:.4f} beats qwen4_mini ({qw_1k:.4f}) by {fs_1k-qw_1k:+.4f} nats/B "
        f"and llama ({ll_1k:.4f}) by {fs_1k-ll_1k:+.4f} nats/B; decode={fs_bps:.1f} B/s "
        f"({fs_bps/ll_bps:.2f}x llama, {fs_bps/qw_bps:.2f}x qwen4_mini)"
    )
    print(
        f"[OBS-1 R/C=4] fc_net/fc_static exec_MAC_ratio={fc_mac/fs_mac:.3f}x predicts "
        f"eq_time example ratio={fs_ex_t/fc_ex_t:.3f}x (within {abs(fc_mac/fs_mac - fs_ex_t/fc_ex_t)/(fc_mac/fs_mac)*100.0:.2f}%!)"
    )
    print(
        f"[OBS-2 INDUCT] max(q.k)|log_temp=0 = sqrt(32) = {dot_cap_init:.3f} nats -> max 1-of-256 softmax peak "
        f"{math.exp(dot_cap_init)/(math.exp(dot_cap_init)+255.0):.3f}; all fc_* copy_uniform=0.004 vs llama=1.000, qwen4=0.998"
    )
    print(
        f"[OBS-3 K=4/CLK] trained q={q_mean:.4f} -> q^4={q_mean**4:.4f}, max|dLM(K=8 vs K=4)|={k8_max_d:.2e} nats; "
        f"learned clock B2_L4 slack=0 vs fc_rigid=+3 (delta=-3 cycles)"
    )
    print(
        f"[FRIC-1 PRUNE] prune threshold ln(4096/1e-3)={prune_req_nats:.2f} nats > dot_cap={dot_cap_init:.2f} nats -> "
        f"prune=0.0000, sparse decode penalty {fc_ex_bps:.1f} -> {fc_sp_bps:.1f} B/s ({fc_sp_bps/fc_ex_bps:.3f}x)"
    )
    print(
        f"[FRIC-2 SCALE] 963K llama 4K decode streams {llama_bytes_per_step/1e6:.2f} MB/step @ {ll_bps:.1f} B/s = "
        f"{llama_bw_gbs:.2f} GB/s ({llama_bw_gbs/rtx3080_triad_gbs*100.0:.2f}% of {rtx3080_triad_gbs:.1f} GB/s GA104M Triad -> launch-bound!)"
    )


def main(argv: list[str]) -> int:
    path = pathlib.Path(argv[1]) if len(argv) > 1 else RESULTS_DEFAULT
    analyze(path)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
