# FINDINGS — `P711`/`LPI-142`: Thinking Machines `inkling-2-mini-base`
**HF:** `thinkingmachines/Inkling-2-Mini-Base` | **License:** Apache-2.0 | **Released:** 2026-12-11

## Architecture (from HF `config.json`)
- **Class:** Multimodal looped MoE transformer (`inkling2_loop`), image+text in / text out
- **Params:** 26.4B total | 3.4B active/token, 5.4B (3 loop passes)
- **Layers:** 24 stored; middle 12 (layers 6–17) looped 3× → 48 layer applications
- **Hidden:** 2304 | **Heads:** 24 Q / 8 KV (GQA 3:1) | **Head dim:** 128
- **MoE:** 128 routed experts, top-8/token, intermediate_size=1152/expert, 0 shared
- **Attention:** Hybrid local (sliding_window=1024, 21/24 layers) + global
- **Context:** 512K | **Vocab:** 201,024 | **Norm:** RMSNorm | **Logit softcap:** 30.0
- **Loop gate:** rank-64 learned inter-pass gate + attention residuals
- **Vision encoder:** 23 layers, hidden 1024, patch 20, projects to 4096
- **Numerics:** Native NVFP4 (4-bit) experts + MXFP8 (8-bit) last 4 layers
- **Lineage:** 384 experts → pruned 2/3 → 128; healed via 1T-token distillation; pre-SFT/RL checkpoint
## Local 8 GiB VRAM Verdict: **DOES NOT FIT**
- On-disk (mixed NVFP4+MXFP8): **18.18 GiB** (19.53 GB, 1,244 tensors, 1 shard); pure INT4: 12.29 GiB > 8 GiB; BF16: 49.17 GiB
- Realistic minimum: ~16+ GiB VRAM. Manufacturer rec: 32GB+ (DGX Spark 128GB).

## SOP-19: 2/7 pillars hit
- **Optimization/Quantization (5):** pruning mask + post-training perturbation → SiliQuant/Weft
- **Architecture/Silicon (2):** recurrent loop state transport → HoloSphere/SiliKernels
- **RAG collision:** `portal:P337` already covers LoRA fine-tuning of Inkling 2 Mini (EXP-Q121)

## Top 3 Research Avenues
1. **Interpretability:** Base-vs-post-trained ΔW diffing via transverse-interp weight-space Laplacian — cleanest possible pair (same arch, pretraining, pruning)
2. **Quantization:** Native NVFP4 weight distribution vs. post-hoc quant — does QAT reshape weight tails? Direct SiliQuant PC-WSC/Hadamard application
3. **Training:** Controlled LoRA specialization from clean base, decomposing SFT vs. RL against reference post-trained model

## Top Stage-1 Experiment + Kill Gate
**Exp 1 — Base-vs-Post-trained Weight-Space Laplacian Diffing** (EV/cost #1)
- **Hypothesis:** tr(L_ws ΔW) concentrates in attention projections, not MoE experts
- **Hardware:** Cloud 48GB+ GPU or CPU-only 64GB RAM; ~$20-50 + 40GB download
- **Kill gate:** If attention-layer trace ≈ expert-layer trace (Wilcoxon p≥0.01), or LoRA-LoRA null shows equivalent concentration → reject
