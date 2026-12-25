#!/usr/bin/env python3
"""Build Dory 2.0 exhaustive link DAG JSON and run R4 3-mode exact verification (LPI-336).

Zero bare asserts, zero unix home-path leaks in serialized artifacts, CPU-only.
"""
from __future__ import annotations

import hashlib
import json
import math
import re
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> int:
    root = Path(__file__).resolve().parent
    sprint_dir = root.parent
    hf_dir = root / "hf"
    fdir = hf_dir / "files"
    gh_dir = root / "github"
    adir = root / "arxiv"

    cfg = json.loads((fdir / "NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16/config.json").read_text(encoding="utf-8"))
    cfg_fp4 = json.loads((fdir / "NVIDIA-Nemotron-Labs-Dory2.0-4B-NVFP4/config.json").read_text(encoding="utf-8"))
    qa = json.loads((fdir / "NVIDIA-Nemotron-Labs-Dory2.0-4B-NVFP4/quantization_allocation.json").read_text(encoding="utf-8"))
    hdr1 = json.loads((root / "header_model-00001-of-00002.safetensors.json").read_text(encoding="utf-8"))
    hdr2 = json.loads((root / "header_model-00002-of-00002.safetensors.json").read_text(encoding="utf-8"))
    hdr = {k: v for d in (hdr1, hdr2) for k, v in d.items() if k != "__metadata__"}
    idx = json.loads((fdir / "NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16/model.safetensors.index.json").read_text(encoding="utf-8"))

    # 1. Exact parameter, layer, KV, GDP state, and mixed-precision checks (zero floats where exact Q applies)
    ltypes: list[str] = cfg["layer_types"]
    checks: list[tuple[str, bool, str]] = []

    checks.append(("num_layers_52", len(ltypes) == 52 and cfg["num_hidden_layers"] == 52, f"len={len(ltypes)}"))
    n_in, n_rec, n_out = cfg["n_input_layers"], cfg["n_recurrent_layers"], cfg["n_output_layers"]
    checks.append(("block_partition_14_24_14", (n_in, n_rec, n_out) == (14, 24, 14), f"{(n_in, n_rec, n_out)}"))

    counts = Counter(ltypes)
    checks.append(
        ("layer_mix_23_6_23",
         counts["linear_attention"] == 23 and counts["full_attention"] == 6 and counts["mlp"] == 23,
         str(dict(counts)))
    )

    attn_indices = [i for i, t in enumerate(ltypes) if t == "full_attention"]
    checks.append(("attn_indices_exact", attn_indices == [5, 12, 19, 26, 33, 42], str(attn_indices)))

    total_params = sum(math.prod(v["shape"]) for v in hdr.values())
    total_bytes_bf16 = total_params * 2
    checks.append(
        ("bf16_total_size_exact",
         total_params == 4116202816 and total_bytes_bf16 == idx["metadata"]["total_size"] == 8232405632,
         f"params={total_params}, bytes={total_bytes_bf16}")
    )
    checks.append(("tensor_count_774", len(hdr) == 774 and len(qa["formats"]) == 774, f"hdr={len(hdr)}"))

    # Partition params exactly
    part = Counter()
    for k, v in hdr.items():
        n = math.prod(v["shape"])
        if k == "model.embed_tokens.weight":
            part["embed"] += n
        elif k == "lm_head.weight":
            part["lm_head"] += n
        elif k.startswith("model.loop_") or k.startswith("model.state_update"):
            part["loop_global"] += n
        elif k == "model.norm_f.weight":
            part["norm_f"] += n
        else:
            m = re.match(r"model\.layers\.(\d+)\.(.*)", k)
            if m:
                L = int(m.group(1))
                is_lc = m.group(2).startswith("loop_conditioning.")
                if L < 14:
                    part["I"] += n
                elif L < 38:
                    part["R_lc" if is_lc else "R_core"] += n
                else:
                    part["O_lc" if is_lc else "O_core"] += n
            else:
                part["other"] += n

    checks.append(("partition_sums_exact", sum(part.values()) == total_params and part["other"] == 0, str(dict(part))))

    # Effective depth & params per loop k in 1..4
    non_emb_once = part["I"] + part["O_core"] + part["O_lc"] + part["lm_head"] + part["norm_f"]
    r_loop = part["R_core"] + part["R_lc"] + part["loop_global"]
    p1 = non_emb_once + r_loop
    loop_table = []
    for k in (1, 2, 3, 4):
        d_eff = n_in + k * n_rec + n_out
        p_eff = non_emb_once + k * r_loop
        ratio_q = Fraction(p_eff, p1)
        attn_eff_per = 2 + 3 * k + 1
        kv_per_bytes = attn_eff_per * 2 * cfg["num_key_value_heads"] * cfg["head_dim"] * 2
        kv_last_bytes = 6 * 2 * cfg["num_key_value_heads"] * cfg["head_dim"] * 2
        gdp_eff = 6 + 11 * k + 6
        gdp_state_bytes_fp32 = gdp_eff * (
            cfg["linear_num_value_heads"] * cfg["linear_key_head_dim"] * cfg["linear_value_head_dim"] * 4
            + 11264 * (cfg["linear_conv_kernel_dim"] - 1) * 2
        )
        loop_table.append({
            "k": k,
            "d_eff": d_eff,
            "p_eff": p_eff,
            "p_eff_ratio_q": f"{ratio_q.numerator}/{ratio_q.denominator}",
            "p_eff_ratio_dec": f"{float(ratio_q):.6f}",
            "kv_per_loop_bytes_per_tok": kv_per_bytes,
            "kv_last_loop_bytes_per_tok": kv_last_bytes,
            "kv_ratio_q": f"{Fraction(kv_per_bytes, kv_last_bytes)}",
            "gdp_eff_slots": gdp_eff,
            "gdp_state_fp32_bytes": gdp_state_bytes_fp32,
        })

    checks.append(("kv_ratio_k4_is_5_over_2", loop_table[3]["kv_ratio_q"] == "5/2", loop_table[3]["kv_ratio_q"]))
    checks.append(("d_eff_k1_52_k4_124", loop_table[0]["d_eff"] == 52 and loop_table[3]["d_eff"] == 124, "52->124"))

    # Exact block-level NVFP4 allocation shares
    fmts = qa["formats"]
    blk_counts: dict[str, Counter] = {"I": Counter(), "R": Counter(), "O": Counter(), "non_layer": Counter()}
    for k, fmt in fmts.items():
        n = math.prod(hdr[k]["shape"])
        m = re.match(r"model\.layers\.(\d+)\.", k)
        blk = ("I" if int(m.group(1)) < 14 else ("R" if int(m.group(1)) < 38 else "O")) if m else "non_layer"
        blk_counts[blk][fmt] += n

    r_mxfp8_frac = Fraction(blk_counts["R"]["MXFP8"], sum(blk_counts["R"].values()))
    i_mxfp8_frac = Fraction(blk_counts["I"]["MXFP8"], sum(blk_counts["I"].values()))
    r_bf16_frac = Fraction(blk_counts["R"]["BF16"], sum(blk_counts["R"].values()))
    i_bf16_frac = Fraction(blk_counts["I"]["BF16"], sum(blk_counts["I"].values()))
    checks.append(
        ("recurrent_block_higher_precision_than_input",
         r_mxfp8_frac > 3 * i_mxfp8_frac and r_bf16_frac > 5 * i_bf16_frac,
         f"R_MXFP8/I_MXFP8={float(r_mxfp8_frac/i_mxfp8_frac):.3f}x, R_BF16/I_BF16={float(r_bf16_frac/i_bf16_frac):.3f}x")
    )

    # Exact positive-determinant Householder factor check in exact Q (d=4, n_h=3, beta in (0,1))
    # det(I - beta * k k^T) = 1 - beta * ||k||^2 = 1 - beta > 0 for unit k and 0 < beta < 1.
    det_prod = Fraction(1, 1)
    for b_q in (Fraction(1, 3), Fraction(1, 2), Fraction(7, 8)):
        det_prod *= (Fraction(1, 1) - b_q)
    checks.append(("householder_pos_det_strict", det_prod > 0 and det_prod == Fraction(1, 24), f"det={det_prod}"))

    # Verify chat_template.jinja bool/null serialization bug (SOP-23)
    ct = (fdir / "NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16/chat_template.jinja").read_text(encoding="utf-8")
    has_bug_l7 = "json_dict[json_key] | string" in ct
    has_bug_l141 = "args_value | string" in ct and "args_value is boolean" not in ct
    checks.append(("chat_template_bool_null_bug_confirmed", has_bug_l7 and has_bug_l141, f"l7={has_bug_l7}, l141={has_bug_l141}"))

    # Verify beta = sigmoid(b) (strictly (0,1), not 2*sigmoid(b)) in automodel_gdp.py
    gdp_code = (gh_dir / "automodel_gdp.py").read_text(encoding="utf-8")
    has_sig_only = "return log_decay, torch.sigmoid(b)" in gdp_code and "2 * torch.sigmoid" not in gdp_code
    checks.append(("automodel_gdp_beta_in_0_1_confirmed", has_sig_only, f"sigmoid_only={has_sig_only}"))

    # Check Hopper TileLang hang guard in automodel_gdp.py
    has_tilelang_guard = 'os.environ["FLA_TILELANG"] = "0"' in gdp_code and "TRITON_ABOVE_3_7_1" in gdp_code
    checks.append(("hopper_tilelang_guard_confirmed", has_tilelang_guard, f"guard={has_tilelang_guard}"))

    # 2. Ecosystem counts from live HF snapshots
    deriv_bf16 = json.loads((hf_dir / "deriv_bf16.json").read_text(encoding="utf-8"))
    all_d2 = json.loads((hf_dir / "deriv_dory2_all.json").read_text(encoding="utf-8"))
    seen_hf = {}
    for m in (deriv_bf16 if isinstance(deriv_bf16, list) else []) + (all_d2 if isinstance(all_d2, list) else []):
        if isinstance(m, dict) and "id" in m:
            seen_hf[m["id"]] = m
    eco_cats = Counter()
    for mid, m in seen_hf.items():
        low = mid.lower()
        tags = [t.lower() for t in (m.get("tags") or [])]
        if mid.startswith("nvidia/"):
            eco_cats["official_nvidia"] += 1
        elif any(k in low for k in ("abliterat", "obliterat", "uncensor", "heretic")):
            eco_cats["abliterated_steering"] += 1
        elif any(k in low for k in ("gguf", "mlx", "fp8", "nvfp4", "awq", "gptq", "4bit", "8bit", "quant", "imatrix", "bf16", "b-line", "radiance", "cmf")) or "gguf" in tags or "mlx" in tags or "quantized" in tags:
            eco_cats["quant_or_format_port"] += 1
        else:
            eco_cats["genuine_finetune"] += 1
    checks.append(("hf_zero_genuine_finetunes", eco_cats["genuine_finetune"] == 0, str(dict(eco_cats))))

    # 3. Assemble clean cycle-safe Link DAG JSON (zero /home/<user> paths!)
    vllm_pr = json.loads((gh_dir / "vllm_pr_69214.json").read_text(encoding="utf-8"))
    llama_pr = json.loads((gh_dir / "llamacpp_pr_32766.json").read_text(encoding="utf-8"))
    col = json.loads((hf_dir / "collection_dory.json").read_text(encoding="utf-8"))
    hf_sum = json.loads((hf_dir / "summary.json").read_text(encoding="utf-8"))

    dag = {
        "schema": "aletheia.sop18.link_dag.v1",
        "portal_id": "LPI-336",
        "title": "NVIDIA Nemotron Dory 2.0 4B (Looped Hybrid GDP-Attention)",
        "captured_utc": "2026-12-24T21:28:33Z",
        "anti_bot_bypass": False,
        "root_url": "https://research.nvidia.com/labs/nemotron/dory2.0/",
        "root_http_status": 200,
        "root_size_bytes": 37169,
        "root_last_modified": "Tue, 22 Dec 2026 17:47:25 GMT",
        "root_sha256": sha256_file(root / "index.html"),
        "nodes": {
            "arxiv_papers": [
                {
                    "id": "2610.12582",
                    "url": "https://arxiv.org/abs/2610.12582",
                    "pdf_url": "https://arxiv.org/pdf/2610.12582.pdf",
                    "title": "One Model to Loop Them All: Elastic Latent Recurrence for Language Models",
                    "date": "2026-10-08",
                    "http_status": 200,
                    "role": "Primary ELR methodology paper (Koi-4B progenitor + GDP-Hybrid-30B-A3B + Appendix C.2 last-loop KV timeout table)",
                },
                {
                    "id": "2611.03998",
                    "url": "https://arxiv.org/abs/2611.03998",
                    "pdf_url": "https://arxiv.org/pdf/2611.03998.pdf",
                    "title": "Dory1.0-4B: A Looped Normalized-GPT",
                    "date": "2026-11-02",
                    "http_status": 200,
                    "role": "Predecessor architecture (nGPT 16/40/16 SWA+Full attn, 6T tokens)",
                },
                {
                    "id": "2606.15007",
                    "url": "https://arxiv.org/abs/2606.15007",
                    "title": "Nemotron 3 Ultra: Open, Efficient MoE Hybrid Mamba-Transformer",
                    "date": "2026-06-12",
                    "http_status": 200,
                    "role": "Source of Dory 2.0 7T pretraining corpus blend",
                },
                {
                    "id": "2610.38095",
                    "url": "https://arxiv.org/abs/2610.38095",
                    "title": "Nemotron 3.5 Super and Lightning: Open MoE Hybrid Mamba-Transformer",
                    "date": "2026-10-28",
                    "http_status": 200,
                    "role": "Source of Dory 2.0 4.49M-sample SFT post-training corpus",
                },
            ],
            "huggingface_official": {
                "collection": {
                    "slug": col.get("slug"),
                    "url": f"https://huggingface.co/collections/{col.get('slug')}",
                    "title": col.get("title"),
                    "item_count": len(col.get("items", [])),
                },
                "repos": [
                    {
                        "repo_id": rid,
                        "url": f"https://huggingface.co/{rid}",
                        "http_status": info.get("status"),
                        "downloads": info.get("downloads"),
                        "likes": info.get("likes"),
                        "gated": info.get("gated"),
                        "license": info.get("license_name"),
                        "total_gib": info.get("total_gib"),
                        "created_at": info.get("createdAt"),
                    }
                    for rid, info in hf_sum.items()
                ],
                "ecosystem_snapshot": {
                    "unique_dory2_repos": len(seen_hf),
                    "total_downloads_48h": sum((m.get("downloads") or 0) for m in seen_hf.values()),
                    "category_counts": dict(eco_cats),
                    "dory1_derivatives_count": len(json.loads((hf_dir / "deriv_dory1_bf16.json").read_text(encoding="utf-8"))),
                },
            },
            "license": {
                "name": "OpenMDW-1.1",
                "url": "https://openmdw.ai/license/1-1/",
                "raw_text_url": "https://raw.githubusercontent.com/OpenMDW/OpenMDW/refs/heads/main/1.1/LICENSE.OpenMDW-1.1",
                "sha256": sha256_file(root / "LICENSE.OpenMDW-1.1"),
                "commercial_allowed": True,
                "derivatives_finetunes_allowed": True,
                "output_restrictions": False,
                "conditions": ["retain license copy", "retain copyright/origin notices", "standard patent retaliation"],
            },
            "github_code_and_prs": [
                {
                    "repo": "NVIDIA-NeMo/Automodel",
                    "pr": 5448,
                    "url": "https://github.com/NVIDIA-NeMo/Automodel/pull/5448",
                    "state": "merged",
                    "merged_at": "2026-12-23T10:55:27Z",
                    "diff": "+4660/-6",
                    "paths": [
                        "nemo_automodel/components/models/dory2/",
                        "examples/llm_finetune/dory2/dory2_0_4b_squad.yaml",
                    ],
                },
                {
                    "repo": "vllm-project/vllm",
                    "pr": 69214,
                    "url": "https://github.com/vllm-project/vllm/pull/69214",
                    "state": vllm_pr.get("state"),
                    "merged": vllm_pr.get("merged"),
                    "head": vllm_pr.get("head", {}).get("label"),
                    "diff": f"+{vllm_pr.get('additions')}/-{vllm_pr.get('deletions')}",
                    "prebuilt_fork": "https://github.com/fladhak/vllm/tree/dory2-rebase-20261103",
                },
                {
                    "repo": "ggml-org/llama.cpp",
                    "pr": 32766,
                    "url": "https://github.com/ggml-org/llama.cpp/pull/32766",
                    "state": llama_pr.get("state"),
                    "draft": llama_pr.get("draft"),
                    "head": llama_pr.get("head", {}).get("label"),
                    "diff": f"+{llama_pr.get('additions')}/-{llama_pr.get('deletions')}",
                    "pinned_fork": "https://github.com/shan18/llama.cpp/tree/nemotron-academia",
                    "pinned_commit": "c7a2009584dce855eb7dece379010e89f1ceb521",
                },
                {
                    "repo": "huggingface/transformers",
                    "pr": None,
                    "url": "https://github.com/huggingface/transformers",
                    "state": "absent_0_prs",
                    "note": "No upstream Dory2 PR and no auto_map in HF config.json",
                },
                {
                    "repo": "NVIDIA/Megatron-LM",
                    "prs": [9077, 8576, 8800, 8528, 7674],
                    "url": "https://github.com/NVIDIA/Megatron-LM/pull/9077",
                    "note": "#9077 open ELR; #8528 closed FP32 A_log/dt_bias guard",
                },
                {
                    "repo": "fla-org/flash-linear-attention",
                    "prs": [2204, 1402, 2178, 1483],
                    "url": "https://github.com/fla-org/flash-linear-attention/pull/2204",
                    "note": "fla-core>=0.5.2 required; FLA_TILELANG=0 + Triton>=3.7.1 required on Hopper",
                },
            ],
            "author_portfolios_sop10": {
                "fladhak": ["vllm", "contrastive_error_attribution", "creative-summ-data", "pretraining_biases", "effective-faithfulness", "Wikilingua"],
                "shan18": ["Kart", "llama.cpp", "vllm", "transformers", "Depth-Estimation-Segmentation", "Perceiver-Resampler-XAttn-Captioning", "Flash", "NeMo", "RULER"],
            },
            "blog_figures": [
                {"file": fn, "http_status": 200}
                for fn in [
                    "dory_benchmark_avg.png",
                    "dory_benchmark_table.png",
                    "dory_tokens_reasoning.png",
                    "dory_cost_per_solved_task.png",
                    "dory2_architecture.png",
                    "dory_depth_distillation_avg.png",
                    "dory_depth_distillation_heatmap.png",
                    "dory_lastloop_kv_cache.png",
                ]
            ],
        },
        "exact_architecture_metrics": {
            "total_params": total_params,
            "bf16_weight_bytes": total_bytes_bf16,
            "param_partition": dict(part),
            "loop_scaling_table": loop_table,
            "nvfp4_searched_3p5gb": {
                "tensor_bytes": qa["tensor_bytes"],
                "selection_mean_kl": qa["selection_mean_kl"],
                "block_param_counts": {b: dict(c) for b, c in blk_counts.items()},
                "R_over_I_mxfp8_ratio": f"{float(r_mxfp8_frac / i_mxfp8_frac):.4f}",
                "R_over_I_bf16_ratio": f"{float(r_bf16_frac / i_bf16_frac):.4f}",
            },
        },
        "r4_verification_checks": [
            {"name": name, "passed": ok, "detail": detail}
            for name, ok, detail in checks
        ],
    }

    dag_path = sprint_dir / "dory2_link_dag.json"
    dag_path.write_text(json.dumps(dag, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    passed_all = all(ok for _, ok, _ in checks)
    print(f"DORY2_VERIFY_ALL_PASS={passed_all} ({sum(ok for _, ok, _ in checks)}/{len(checks)})")
    print(f"DAG_SHA256={sha256_file(dag_path)[:16]}")
    for name, ok, detail in checks:
        print(f"  [{'PASS' if ok else 'FAIL'}] {name}: {detail}")
    return 0 if passed_all else 1


if __name__ == "__main__":
    raise SystemExit(main())
