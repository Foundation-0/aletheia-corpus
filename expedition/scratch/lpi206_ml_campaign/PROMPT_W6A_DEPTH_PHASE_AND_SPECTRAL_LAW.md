You are executing Strike W6-A (LPI-207 / LPI-209): Causal Depth-Phase-Transition & Spectral-Mechanism Probe (Why Does Attn-MLP Flip Sign With Depth, and Why Does AdamW Drive W_O W_V Re/Im to ~7x While Muon Holds ~1.9x?).

CRITICAL CONSTRAINTS:
- STRICTLY CPU-ONLY & OFFLINE (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`). Never touch GPU0.
- Wrap PyTorch runs in `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 -- ...` (NO `--require-gpu-idle`).
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`.
- ZERO bare `assert` statements in any Python code.
- Full 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) with byte-identical canonical JSON across all 3 runs! Keep single script run <= 60s on CPU so 3x R4 finishes cleanly within ~3 min!

TWO SHARP FALSIFIABLE SCIENTIFIC QUESTIONS FROM `W5-A` (WITH FULL `SOP-25 x SOP-27` LAYER-PEELING!):
1. **Question 1 — The Depth Homeostatic Phase Transition Hypothesis (`cos(Δh_attn, Δh_mlp)` & `radial cross` vs Depth $L$):**
   - In `W5-A` (depth `L = 4`), pooled Attn-MLP write cosine (`+0.13..+0.23`) and radial cross (`+0.25..+0.47`) were POSITIVE, yet in pretrained `Qwen` (`L = 24`) and `SmolLM2` (`L = 30`) they were strongly NEGATIVE (`cos = -0.15 / -0.13`, `cross = -0.08 / -0.10`), while `Hone-Muon` (`L = 12`) had negative `cos = -0.065` and positive `cross = +0.235`!
   - **TEST:** Using the same fast, clean Pre-RMSNorm causal Transformer architecture & structured copy+bracket task from `scripts/probe_w5a_2x2_causal_arrangement.py` (with `d_model = 48` or `64` to stay super fast!), sweep **Depth $L \in \{2, 4, 8, 12\}$** (2 seeds each = 16 tiny models) under BOTH **`AdamW` (shell-matched)** and **`Muon` (shell-matched)** (plus a **Residual-Scale `1/sqrt(L)` control** at `L = 12` to test `T2` — whether negative Attn-MLP opposition is driven by residual stream norm saturation / unscaled residual accumulation vs depth itself!).
   - **MEASURE per depth $L$ and per layer index $l/L$:**
     - Held-out CE & Acc,
     - Mid-stack `cos(Δh_attn, Δh_mlp)`, `radial corr`, and `radial cross` (BOTH pooled AND split by copy-positions vs non-copy positions!),
     - Residual norm growth ratio `||h_{L-1}|| / ||h_0||`!
   - **FALSIFIER:** If `cos(Δh_attn, Δh_mlp)` stays positive all the way to `L = 12` (or stays identical when residual scale `1/sqrt(L)` is applied), then depth alone is FALSE BEDROCK — peel why pretrained LLMs flip negative (e.g., training duration / weight decay / vocabulary entropy / residual norm saturation / Pre-LN variance)!

2. **Question 2 — Exact Algebraic Origin of the AdamW (`Re/Im ~ 7x`) vs Muon (`Re/Im ~ 1.9x`) Spectral Law:**
   - In `W5-A`, AdamW produced `W_O W_V` eigenvalue `Re/Im = 7.06–7.56x` while Muon produced `1.89–1.99x` (matching `Hone-Muon`'s `1.88x`!).
   - **HYPOTHESIS TO PEEL (`T1-T4`):** Why does AdamW amplify real eigenvalues in `W_O W_V` (`~7x`) while Muon holds `~1.9x`? Test THREE exact mechanisms directly during training (logging checkpoints at step `0, 20%, 50%, 100%`) plus ONE decisive ablation (`SGD+Momentum` with NO coordinate-wise diagonal preconditioning AND NO Newton-Schulz orthogonalization!):
     - **(a) Effective Rank / Singular-Value Concentration (`T2`):** Does AdamW produce **low-rank `W_O W_V`** (where a few dominant real copying modes drown out complex pairs, making `max|Re|/max|Im|` huge), while Newton-Schulz orthogonalization in Muon keeps singular values **flat / high-rank** (keeping random-like Ginibre `Re/Im ~ 1.9x` even while still encoding the exact same copy circuit!)? Measure `r_eff(W_O W_V)`, top-1/median singular value ratio, AND **`max|Re|/max|Im|` vs `median|Re|/median|Im|` vs Ginibre random-matrix null**!
     - **(b) Coordinate-Adaptive vs Orthogonal vs Isotropic (`T3`):** Compare `AdamW` vs `Muon` vs `SGD+Momentum` (same task, same `L=4` shell-matched, 2 seeds): if `SGD+Momentum` looks like `AdamW` (`high Re/Im`) then **Muon's polar orthogonalization** is the cause; if `SGD+Momentum` looks like `Muon` (`low Re/Im`) then **AdamW's diagonal coordinate scaling** is the cause!
     - **(c) Weight-Decay / Update Norm Control (`T1`):** Verify that the `Re/Im` split persists even when weight norms `||W_O||_F, ||W_V||_F` and `CE` are matched!

3. **MANDATORY `SOP-25 x SOP-27` RECURSIVE WHY-PEEL (`T1-T4`):**
   Record exact T1–T4 false-bedrock sieve results for BOTH Question 1 and Question 2 (certifying T4 bedrock or tagging explicit `FALSE_BEDROCK_SUSPECT` open boundary!).

OUTPUTS (under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/`):
1. `scripts/probe_w6a_depth_phase_and_spectral_law.py` (3x R4 verified, 0 bare asserts) + `w6a_results.json`
2. `REPORT_W6A_DEPTH_PHASE_AND_SPECTRAL_LAW.md` (complete tables, trajectories, SGD+Momentum 3-way ablation, T1-T4 peel, & architectural implications)
3. `RECEIPT_W6A.md` (STRICTLY <= 25 lines: Depth sweep table `L=2,4,8,12` + `1/sqrt(L)` control, 3-way optimizer spectral table `AdamW vs Muon vs SGD+Mom` with `Re/Im`, `r_eff`, `sv_top/med`, exact T4 verdicts, R4 PASS status, SHA-256 hashes).
