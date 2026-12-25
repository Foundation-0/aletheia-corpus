# Wave-2 Laptop Frontier & Clean-Slate Post-Transformer Architecture Blueprint (`@frontier-arch-scout`)

## Role & Constraints
- Load your role profile from `$HOME/.gemini/config/plugins/aletheia-research/profiles/architect.md` (if present; otherwise `profiles/explorer.md`).
- **STRICT ZERO GPU USAGE!** Do NOT acquire `heavy_model_loader.lock`, do NOT run CUDA kernels, do NOT load multi-GB weights into RAM/VRAM (`@dory-stage1b-cloud` owns the RTX 3080 right now). Pure CPU/metadata/math/engineering architecture design so the exact executable blueprint & code kit are ready the moment the RTX 3080 frees up!
- Keep context lean (`rg -n`, `<=120L` slices, no dumping giant JSONs).

## Two Concrete Objectives (Zero Incremental Fluff — Build the Next Leap!)

### Part A: Wave-2 Cutting-Edge Laptop-Native Model Audit (RTX 3080 `8 GiB` VRAM, `sm_86`, `31 GiB` RAM)
The PI asked that after Dory 2.0 4B (`CrystalSpec v7`), we target ONLY the newest, strongest, most cutting-edge models that can run natively on this laptop (`8 GiB` VRAM RTX 3080, even if fine-tuning/distillation uses small Modal H200/Nebius runs) — specifically evaluating:
- `Gemma 4` (`E2B` / `E4B` — check local cache `$HOME/.cache/huggingface/`, `$HOME/hf-releases/`, or public HF metadata via lightweight API/Python `huggingface_hub` metadata-only `hf_hub_download(..., filename="config.json")` — NEVER download weights!)
- `Nanbeige4.3-3B` / `Inkling-2-Mini` / `Muse Glimmer 1.5` / `Mistral 5 Nano` (or newest public Mistral/Qwen4/Nemotron/Gemma4 2B–9B / MoE models that fit `<=6.8 GiB` in W4/W8 + KV cache on `8 GiB` RTX 3080!)
For each real, verifiable candidate model:
1. Pull exact architectural specs (`config.json` metadata ONLY: param count, active params if MoE, hidden size, layers, GQA/MLA/hybrid Mamba/GDN/loop structure, activation function `relu²`/`swiglu`/`geglu`, RoPE/NoPE, vocabulary size, license).
2. Compute exact `sm_86` RTX 3080 (`512 GB/s` theoretical / `~380 GB/s` practical bandwidth, `8 GiB` VRAM) memory & tok/s roofline table under our verified `SiliQuant` mixed W4/W8 + sparse activation + parallel MTP-4 sidecar stack (`Moissanite-Labs/kernels` #42/#43 + `Moissanite-Labs/quant` #213/#214).
3. Check which of tonight's **new mathematical breakthroughs** transfer DIRECTLY into each candidate (e.g., `PCS-WY` complex rank-1 contractive scan for hybrid linear-attention/GDN/Mamba layers, `Causal O(1) Ewald` for sliding-window/local layers, `S_act <= sqrt(3)` product-sphere quantization caps for high-outlier projections, `0.02*||h_hat(k=1)-sg(h_hat(k=4))||^2` for looped/recurrent blocks).
4. Rank the Top 2 Wave-2 targets with exact EV/cost estimates (`Modal H200` + `Nebius` budget well within remaining `$30+` / `$85+` balances).

### Part B: Clean-Slate Post-Transformer Micro-Architecture Spec & Ready-to-Run CPU-Verified Harness (`CrystalSpinor-0`)
We want genuinely **new structures and technologies**, not just incremental quantization of existing Transformers!
Using `@peer-spinor-neon`'s Round 1 `PCS-WY` (`H(u; r, phi) = I - (1 - r e^{i phi}) u u*` + Hopf readout on `(S^2)^m`, `S_act <= sqrt(3)`), `@dory-lyap-su2-probe`'s `Causal O(1) Ewald` (`100.00%` 4x OOD recall), `more/1.jpeg`'s analytical `4:1` $D_4$ 9-pt Laplacian + symplectic precession (`+14.2 pp`), and Dory 2.0's `68.7°` readout-exit separation (separating contractive reasoning loop from projective readout exit):
1. Design **`CrystalSpinor-0`** — a crisp, minimal, clean-slate `~0.5M–2M` parameter architecture with **ZERO RMSNorm, ZERO LayerNorm, ZERO RoPE**, exact `O(1)` inference state per token + `O(log T)` parallel Compact-WY training scan, exact `(S^2)^m` `S_act = sqrt(3)` activation crest bound (targeting `0.000 pp` Q1.15 / W4A8 drop out of the box!), exact `Causal O(1) Ewald` orthogonal memory head for `4x–8x` OOD associative recall, and an explicit isometric/projective **exit-rotation readout head** (so contraction never fights readout!).
2. Write a **clean, self-contained, CPU-tested prototype + exact ablation testbench** at `$HOME/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/`:
   - `crystalspinor_model.py` (PyTorch module — test strictly on `CUDA_VISIBLE_DEVICES=""` CPU with tiny batch/shape sanity check, `0` GPU!).
   - `verify_crystalspinor_invariants.py` — exact-$\mathbb{Q}$ / CPU invariant check verifying: (i) strict `S_act <= sqrt(3)` across all product-sphere channels, (ii) exact equivalence between sequential recurrent `O(1)` step and chunked Compact-WY parallel scan (`< 1e-6` float64 / `0` exact-$\mathbb{Q}$), (iii) exact `varphi`-decoupling and zero-CFL contraction on polar caps, (iv) clean separation of contractive workspace vs isometric readout exit.
   - `BENCHMARK_PROTOCOL.md` — exact preregistered Stage-1 RTX 3080 (`<10 min` total runtime!) ablation protocol comparing `CrystalSpinor-0` vs matched-parameter `Looped-TF` (RoPE+RMSNorm), `Local-LLG` (no Ewald), `Zero-Precession (gamma=0)` ($\lambda_{\text{Lyap}}$-matched!), and `W4A8 / Q1.15` post-training quantization on both byte-level LM (`1x -> 4x` OOD) and `4x` OOD associative recall + hierarchical parity/eval, with hard falsifiable kill gates!

## Deliverables (Output Dir: `$HOME/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/`)
1. `WAVE2_LAPTOP_FRONTIER_AUDIT.md` — exact verified Wave-2 laptop model comparison + roofline + top-2 picks.
2. `CRYSTALSPINOR_V0_DESIGN.md` + `crystalspinor_model.py` + `verify_crystalspinor_invariants.py` + `BENCHMARK_PROTOCOL.md` — CPU-verified, ready to run on RTX 3080 the instant `@dory-stage1b-cloud` finishes!
3. `FINDINGS.md` (`<=30L`) + `SHA256SUMS`.
4. Post `<=8L` `[done]` on the swarm board (with `FINDINGS.md` path + sha256 + Top-2 Wave-2 picks + `CrystalSpinor-0` invariant pass summary) and call `swarm_wait` in the same final turn!
