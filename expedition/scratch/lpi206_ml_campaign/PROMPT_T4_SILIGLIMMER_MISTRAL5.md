Execute Track 4 of `LPI-206`: **Deep Engineering Unlock of `Moissanite-Labs/siliglimmer` (Muse Glimmer 1.5 — Our #1 Pareto-Frontier Open Model Target!)**

PI Mandate: *"we already started experimenting with the latest open model muse glimmer 1.5 as thats the one to focus on right now being the best pareto frontier open model on the market: https://github.com/Moissanite-Labs/siliglimmer ... create a new set of flagship models that use our huge new math optimization breakthroughs and advances to create a new set of models that blow our old ones out of the water."*

STRICT RULES:
- ZERO Claude models, ZERO paid cloud spend in this stage, ZERO pushing directly to GitHub (stage code/benchmarks cleanly locally first!).
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` for any PyTorch/NumPy execution.

Steps:
1. Clone `https://github.com/Moissanite-Labs/siliglimmer.git` cleanly into `$HOME/Projects/expedition/scratch/lpi206_ml_campaign/siliglimmer_repo` (check all branches, commits, open PRs, issues, `gate10-floor-ceil-2026-12-20/`, and all scripts!). Also check our existing `SiliQuant` repo / `hf-releases` receipts (`SiliGemma-4-E4B-E8Y-PCWSC-C2-4.5bpw`, `SiliQwen-4-35B-A3B-8GB-B2-Pro`, `SilInkling-2-Mini-FormA`) for our proven best `PC-WSC` / `hA16BG128` / `E8Y` code patterns!
2. Perform a complete surgical diagnosis of `Moissanite-Labs/siliglimmer`:
   - Exact architecture of Muse Glimmer 1.5 (layer count, MoE vs dense, vision tower, attention GQA/MLA, `22.567 GiB` Tier-1 footprint, exact tensor dimensions).
   - Why the original BF16 gauge gate failed (`0.125–0.25` vs `<=0.02`) while FP32 passed (`<1e-4`) and exploratory power-of-two `D_v+D_mlp` hit `0.0` on layers 0/3 — connect directly to our verified **`EXP-ML205-01`** theorem (`dyadic_errors = 0` vs `68.09%` off-grid BF16 failure)!
   - Why baseline DFlash speculative decoding hit `1.4503×` vs the `1.8×` target (exact bottleneck: draft acceptance rate, tree width, memory bandwidth, or logit divergence?) and how to push it **past `1.8×–2.4×`**!
   - Why `gate10-floor-ceil-2026-12-20/` landed at **`6.51 bpw`** (conservative floor/ceil with no gauge!) and how **Dyadic-Only ($2^j$) BF16 Gauge + `PC-WSC` ($H_a = H + a\bar h I$) + Schur-Block Compensation + Mixed-Precision Sensitivity Allocation** can crush `6.51 bpw` down to **`~4.0–4.5 bpw`** (fitting comfortably on consumer 16–24 GiB GPUs OR `8 GiB` offloaded!) with **STRICTLY LOWER KL / perplexity degradation** than `6.51 bpw` un-gauged!
   - Why the vision smoke test was empty and the exact fix needed so our flagship Muse Glimmer 1.5 release preserves **full multimodal vision + text quality**!
3. Write and run a **concrete, verified local benchmark script** (`$HOME/Projects/expedition/scratch/lpi206_ml_campaign/bench_t4_siliglimmer_dyadic_pcwsc.py`, 3× R4 `-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare `assert`s) on exact Muse Glimmer 1.5 layer dimensions (and on real cached Muse Glimmer 1.5 layer tensors if present locally — check `~/.cache/huggingface/hub`!) comparing:
   - Baseline A: `siliglimmer` un-gauged `6.51 bpw` / `4.5 bpw` floor-ceil
   - Baseline B: continuous BF16 SmoothQuant gauge (reproducing the `0.125–0.25` BF16 gauge drift!)
   - **Proposed C (`Dyadic-PC-WSC-Schur`):** Integer-exponent dyadic $2^k$ BF16 gauge (`0.0` gauge drift!) + `PC-WSC` ($H_a = H + a\bar h I$) + Schur block compensation at `4.5 bpw` and `4.0 bpw`!
4. Draft a clean, ready-to-apply engineering patch / cloud execution recipe (exact GPU size: H100/H200/B200/B300, estimated wall-time & dollar cost on HF Jobs / Brev / Baseten, exact `siliglimmer` PR diff plan + HF publishing plan `ahrazzle/SiliGlimmer-1.5-...` under `SOP-13`)!
5. Write:
   - `$HOME/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_T4_SILIGLIMMER_UNLOCK.md`
   - `$HOME/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_T4.md` (`<=30` lines with exact architecture facts, benchmark table Baseline A vs B vs C, DFlash unlock path, and cloud-run cost/time estimate).
