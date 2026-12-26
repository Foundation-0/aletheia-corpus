#!/usr/bin/env python3
"""Deterministic CPU-only postmortem & independent KG-V3 verifier for Stage-3 live GPU results.

Zero GPU, zero bare asserts (R4-safe under -I -B, -I -O -B, -I -B -W error),
zero hardcoded host paths, H4=0. Independently re-verifies `stage3_gpu_results.json`
against `../harness/kg_validator.py`, extracts every preregistered per-arm/per-seed
metric, computes exact batch gradient dilution (`tasks_v3.py`), and verifies the
ALiBi coordinate-basis clustering bound (`architecture_v3.py`) + roofline crossover
(`../roofline.py`).
"""

from __future__ import annotations

import json
import math
import pathlib
import random
import sys
from fractions import Fraction
from typing import Any

HERE = pathlib.Path(__file__).resolve().parent
STAGE3_ROOT = HERE.parent
HARNESS_DIR = STAGE3_ROOT / "harness"

if str(STAGE3_ROOT) not in sys.path:
    sys.path.insert(0, str(STAGE3_ROOT))
if str(HARNESS_DIR) not in sys.path:
    sys.path.insert(0, str(HARNESS_DIR))

import architecture_v3 as av3
import kg_validator as kv
import roofline as rf
import tasks_v3 as tv3
import train_and_falsify_stage3 as tr

ARMS = ("llama", "qwen4_mini", "fc_v3_nope_warm", "fc_static_deep_v3")


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def verify_stage3_results(results_path: pathlib.Path) -> dict[str, Any]:
    data = json.loads(results_path.read_text(encoding="utf-8"))
    proto = tr.default_stage3_protocol(slot_seconds=float(data["slot_seconds"]))
    t_flops = int(data["target_algorithmic_flops"])

    seed_reports: dict[str, Any] = {}
    for seed in data["expected_seeds"]:
        sv = data["seeds"][seed]
        pay = {"arms": sv["arms"], "post_exit_vram_mib": data["post_exit_vram_mib"]}
        kg_indep = kv.evaluate_kill_gates_v3(
            pay,
            t_flops,
            proto,
            av3.charged_train_macs_per_seq_v3,
            require_cuda_graph=True,
            flops_fn=av3.charged_train_flops_per_seq_v3,
        )
        _require(kg_indep == sv["kill_gates"], f"Seed {seed} KG mismatch: {kg_indep} != {sv['kill_gates']}")
        _require(kg_indep == sv["prior_kill_gates"], f"Seed {seed} prior KG mismatch")
        _require(kg_indep["gates"]["KG_V3_4_integrity_and_soundness"] is True, f"Seed {seed} KG4 expected True")
        _require(kg_indep["status"] == "FAIL", f"Seed {seed} expected FAIL")

        prim = sv["arms"]["fc_static_deep_v3"]
        ll = sv["arms"]["llama"]
        qw = sv["arms"]["qwen4_mini"]
        nw = sv["arms"]["fc_v3_nope_warm"]

        ll_g = float(ll["decode_4k_exact_graph"]["median_window_bytes_per_s"])
        qw_e = float(qw["decode_4k_exact_eager"]["median_window_bytes_per_s"])
        p_g = float(prim["decode_4k_exact_graph"]["median_window_bytes_per_s"])
        p_s = float(prim["decode_4k_sparse_clustered"]["median_window_bytes_per_s"])
        nw_g = float(nw["decode_4k_exact_graph"]["median_window_bytes_per_s"])

        margins = {}
        for ev_k in ("same_data_eval", "equal_work_eval", "equal_time_eval"):
            margins[ev_k] = {}
            for length in ("256", "1024"):
                k = f"lm_nats_{length}"
                margins[ev_k][length] = {
                    "prim": float(prim[ev_k][k]),
                    "ll_minus_prim": float(ll[ev_k][k]) - float(prim[ev_k][k]),
                    "qw_minus_prim": float(qw[ev_k][k]) - float(prim[ev_k][k]),
                    "nw_minus_prim": float(nw[ev_k][k]) - float(prim[ev_k][k]),
                }

        seed_reports[seed] = {
            "gates": kg_indep["gates"],
            "margins": margins,
            "kg2_eqt": {
                "copy_uniform_256": float(prim["equal_time_eval"]["tasks_256"]["copy_uniform"]),
                "copy_uniform_1024": float(prim["equal_time_eval"]["tasks_1024"]["copy_uniform"]),
                "arith_binary_1024": float(prim["equal_time_eval"]["tasks_1024"]["arith_binary"]),
            },
            "kg3_decode": {
                "ll_graph_bps": ll_g,
                "qw_eager_bps": qw_e,
                "nw_graph_bps": nw_g,
                "prim_graph_bps": p_g,
                "prim_sparse_bps": p_s,
                "speedup_vs_max_base": max(p_g, p_s) / max(ll_g, qw_e),
                "tok_prune_ratio": float(prim["decode_4k_sparse_clustered"]["token_prune_ratio"]),
                "clus_prune_ratio": float(prim["decode_4k_sparse_clustered"]["cluster_prune_ratio"]),
                "cert_violations": int(prim["decode_4k_sparse_clustered"]["local_cert_violations"]),
                "cert_max_ratio": float(prim["decode_4k_sparse_clustered"]["local_cert_max_ratio"]),
                "prim_decode_vram_mib": max(
                    float(prim["decode_4k_exact_graph"]["peak_vram_mib"]),
                    float(prim["decode_4k_sparse_clustered"]["peak_vram_mib"]),
                ),
                "base_decode_vram_mib": max(
                    float(ll["decode_4k_exact_graph"]["peak_vram_mib"]),
                    float(qw["decode_4k_exact_eager"]["peak_vram_mib"]),
                ),
                "trained_log_temps": [float(x) for x in prim["integrity"]["trained_log_temps"]],
            },
        }

    # Exact supervised-token dilution audit in tasks_v3.make_mixed_batch (L=256, BS=16)
    rng = random.Random(370)
    gens = tv3.get_task_generators()
    sup_means: dict[str, float] = {}
    for name, fn in gens.items():
        vals = []
        for _ in range(256):
            _, y = fn(rng, 256)
            vals.append(sum(1 for t in y if t != tv3.IGNORE_INDEX))
        sup_means[name] = sum(vals) / float(len(vals))
    lm_sup = 8.0 * 256.0
    tot_sup = lm_sup + sum(sup_means.values())
    grad_shares = {
        "lm_8ex_pct": 100.0 * lm_sup / tot_sup,
        "copy_uniform_pct": 100.0 * sup_means["copy_uniform"] / tot_sup,
        "lm_to_copy_uniform_ratio": lm_sup / sup_means["copy_uniform"],
        "lm_to_recall_exact_ratio": lm_sup / sup_means["recall_exact"],
        "lm_to_state_parity_ratio": lm_sup / sup_means["state_parity"],
    }

    # Exact-Q roofline crossover & LSE pruning margin bedrock
    n_cross_128 = rf.crossover(128, Fraction(1, 2))
    n_cross_1024 = rf.crossover(1024, Fraction(1, 2))
    _require(n_cross_128 == 35575 and n_cross_1024 == 4447, f"Unexpected roofline crossovers: {n_cross_128}, {n_cross_1024}")
    lse_gap_50pct_nats = math.log(2048.0 / 1e-3)

    # Exact ALiBi position-poisoning vs chronological clustering verification at Seed-371 trained log_temps
    import torch
    import torch.nn.functional as F

    torch.set_num_threads(1)
    torch.manual_seed(371)
    H, N, dk = 4, 4096, 32
    slopes = (0.0625, 0.015625, 0.0, 0.0)
    lts = torch.tensor(seed_reports["371"]["kg3_decode"]["trained_log_temps"], dtype=torch.float32)
    scales = lts.exp() / math.sqrt(float(dk))
    base_dirs = F.normalize(torch.randn(H, 8, dk), dim=-1)
    k_syn = av3.l2norm(torch.matmul(torch.randn(H, N, 8), base_dirs) + 0.35 * torch.randn(H, N, dk), dim=-1) * math.sqrt(float(dk))
    v_syn = torch.randn(H, N, dk) * 0.2
    q_syn = av3.l2norm(torch.matmul(torch.randn(H, 1, 8), base_dirs) + 0.35 * torch.randn(H, 1, dk), dim=-1).squeeze(1) * math.sqrt(float(dk)) * scales.unsqueeze(-1)
    kn = torch.zeros(H, dk)
    vn = torch.zeros(H, dk)
    alibi_probe: dict[str, Any] = {}
    for label, chron in (("pos_blind_kmeans", False), ("chronological_blocks", True)):
        arch = av3.ClusteredCertifiedArchiveV3(kn, vn, alibi_slopes=slopes, n_clusters=128)
        arch.build_prefill_clusters(k_syn, v_syn, chronological=chron, block_size=32)
        y = arch.query(q_syn, delta=1e-3, min_keep_clusters=2, query_pos=N, sync_telemetry=True, sparse_backend="ref")
        ok, rat = arch.verify_query_certificate(q_syn, y, delta=1e-3, query_pos=N)
        _require(ok, f"Certificate failed on {label}")
        km = arch.last_kept_cluster_mask
        _require(km is not None, "Missing kept cluster mask")
        per_h = [round(100.0 * float((~km[h]).sum().item()) / float(arch.n_clusters), 2) for h in range(H)]
        alibi_probe[label] = {
            "tok_prune_pct": round(100.0 * arch.last_pruned_tokens / max(1, arch.last_total_causal_tokens), 2),
            "per_head_clus_prune_pct": per_h,
            "cert_ratio": round(float(rat), 6),
        }

    return {
        "run_id": data["run_id"],
        "overall_status": data["overall_status"],
        "post_exit_vram_mib": data["post_exit_vram_mib"],
        "indep_kg_match_both_seeds": True,
        "seed_reports": seed_reports,
        "grad_shares": grad_shares,
        "lse_gap_50pct_nats": round(lse_gap_50pct_nats, 4),
        "roofline_crossover_w128": n_cross_128,
        "roofline_crossover_w1024": n_cross_1024,
        "alibi_clustering_probe": alibi_probe,
    }


def main() -> None:
    rep = verify_stage3_results(HERE / "stage3_gpu_results.json")
    s0 = rep["seed_reports"]["370"]
    s1 = rep["seed_reports"]["371"]
    print(f"[STAGE-3 GPU INDEPENDENT VERIFY PASS] run_id={rep['run_id']} overall={rep['overall_status']} post_exit_vram={rep['post_exit_vram_mib']} MiB")
    for s_id, sr in (("370", s0), ("371", s1)):
        m = sr["margins"]
        kd = sr["kg3_decode"]
        k2 = sr["kg2_eqt"]
        print(
            f"  Seed {s_id}: KG1..4={list(sr['gates'].values())} | "
            f"EqW(ll-p={m['equal_work_eval']['256']['ll_minus_prim']:+.4f}/{m['equal_work_eval']['1024']['ll_minus_prim']:+.4f}, "
            f"qw-p={m['equal_work_eval']['256']['qw_minus_prim']:+.4f}/{m['equal_work_eval']['1024']['qw_minus_prim']:+.4f}) | "
            f"EqT(ll-p={m['equal_time_eval']['256']['ll_minus_prim']:+.4f}/{m['equal_time_eval']['1024']['ll_minus_prim']:+.4f}, "
            f"qw-p={m['equal_time_eval']['256']['qw_minus_prim']:+.4f}/{m['equal_time_eval']['1024']['qw_minus_prim']:+.4f}) | "
            f"cpU={k2['copy_uniform_256']:.4f}/{k2['copy_uniform_1024']:.4f} arB1k={k2['arith_binary_1024']:.4f} | "
            f"dec4k={kd['prim_graph_bps']:.2f}/{kd['ll_graph_bps']:.2f} ({kd['speedup_vs_max_base']:.4f}x) "
            f"prn={kd['tok_prune_ratio']*100:.2f}% viol={kd['cert_violations']}"
        )
    gs = rep["grad_shares"]
    ap = rep["alibi_clustering_probe"]
    print(
        f"  SOP-25/27 Checks: LM_grad={gs['lm_8ex_pct']:.2f}% copy_u={gs['copy_uniform_pct']:.2f}% ({gs['lm_to_copy_uniform_ratio']:.1f}:1) "
        f"state={gs['lm_to_state_parity_ratio']:.0f}:1 | LSE_50pct_gap={rep['lse_gap_50pct_nats']:.2f} nats | "
        f"ALiBi_kmeans={ap['pos_blind_kmeans']['tok_prune_pct']:.2f}% {ap['pos_blind_kmeans']['per_head_clus_prune_pct']} -> "
        f"chron={ap['chronological_blocks']['tok_prune_pct']:.2f}% {ap['chronological_blocks']['per_head_clus_prune_pct']} | "
        f"N*_w128={rep['roofline_crossover_w128']} N*_w1024={rep['roofline_crossover_w1024']}"
    )


if __name__ == "__main__":
    main()
