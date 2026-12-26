# W7-B: SOP-25 x SOP-27 Recursive Peel — (1) SwiGLU Negative-Feedback Weight Mechanism & (2) V=512 Muon_shell PTQ Surprise

**Environment & Rules (STRICT):**
- CPU-only, offline: `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`
- Python venv: `$HOME/.venvs/aletheia-gpu/bin/python3`
- Guard ALL Python runs via: `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 -- ...` (DO NOT pass `--require-gpu-idle`).
- Enforce 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`), byte-identical JSON output, ZERO bare `assert`s (verify via AST), deterministic seeds, exact numeric provenance.
- **TIME DISCIPLINE:** Keep total script runtime <= ~45–60s per R4 pass. Write `RECEIPT_W7B.md` (<=30 lines) immediately after JSON + report!

## Context (Read First)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W7A_JACOBIAN_PEEL_AND_PAYOFF.md` and inspect `scripts/probe_w7a_jacobian_peel_and_payoff.py` and `w7a_results.json`.

## Part 1 — Live Pretrained SwiGLU Mechanism Peel (`Qwen2.5-0.5B`, `SmolLM2-360M`, `Hone-Muon-125M`)
W7-A proved that 95–97% of the negative-feedback gain `g_nat(a)` (`-0.403 / -0.234 / -0.023`) comes from the **frozen-RMSNorm2 pure MLP Jacobian** (`-0.392 / -0.223 / -0.030`), is MORE negative on `a` than on `z_tail` in 40/46 middle calls, and causes `1.8x–3.2x` higher next-token KL when removed (`cancel_off`) than matched orthogonal nulls.

Now peel **inside SwiGLU** (`MLP(u) = W_down (silu(W_gate u) * (W_up u))`) on the exact same prompts, middle calls, and `t >= 1` tokens:
1. **Exact Branch Factorization (`Value-branch` vs `Gate-branch`):**
   - For frozen-scale input `u = gamma * x / rms(x)` and scaled perturbation `du = gamma * a / rms(x)`:
   - Exact first-order frozen-MLP Jacobian along `a`:
     - **Value-branch:** `dv_val = W_down (silu(W_gate u) * (W_up du))`
     - **Gate-branch:** `dv_gate = W_down ((silu'(W_gate u) * (W_gate du)) * (W_up u))`
     - Check linear-sum residual vs finite difference `MLP(u + eps*du) - MLP(u)` (exact verification!).
   - Compute exact directional gains `g_val(a) = (a · dv_val) / ||a||^2` and `g_gate(a) = (a · dv_gate) / ||a||^2` (plus exact finite-step `g_frz(a)` comparison!).
   - **Falsifiable question:** Which branch carries the `-0.392 / -0.223 / -0.030` negative feedback — the **Value branch** (linear map through currently active neurons), the **Gate branch** (SiLU gate switching neurons off/on in response to `a`), or both?!
2. **Neuron Sparsity / Localization ("Dedicated Eraser Neurons" vs Distributed Circuit):**
   - Decompose `a · dv_val = sum_k c_k` and `a · dv_gate = sum_k d_k` across all intermediate SwiGLU channels `k = 1..d_ff`!
   - Measure what fraction of the total negative feedback is carried by the **top-1%**, **top-5%**, and **top-10%** most-negative channels (per token AND per static channel averaged over all tokens — distinguishing *static dedicated eraser neurons* from *token-routed sparse channels*!).
3. **Weight-Space Operator Alignment with `W_O` (Static Subspace Coupling & Cross-Layer Lag):**
   - For each middle call `l`, compute the normalized quadratic form / trace of the frozen MLP Jacobian on the **actual attention output matrix `W_O^{(l)}`**:
     - `tau_same = tr(W_O^{(l)T} J_frz^{(l)} W_O^{(l)}) / ||W_O^{(l)}||_F^2` (averaged across tokens via Hutchinson or exact SVD top-r of `W_O`, or exact `W_O` columns — note `W_O` has shape `(d, d)` or `(d, n_kv*...)`, we can compute exact `sum_j (W_O[:,j])^T J_frz (W_O[:,j]) / ||W_O||_F^2` cheaply via batched matmul or exact rank-r / 16 random projections in `col(W_O)`! Actually `W_down @ (diag(g) @ (W_up @ W_O))` on a mean gate vector is O(d * d_ff) — even exact on a 16-vector sample per layer is <1s!).
     - Compare: `tau_same (W_O^{(l)})` vs `tau_prev (W_O^{(l-1)})` vs `tau_next (W_O^{(l+1)})` vs `tau_iso (I_d / d)` vs `tau_permuted_Wdown`!
     - **Falsifiable question:** Does `J_frz^{(l)}` specifically couple to its **own layer's `W_O^{(l)}`**, or a **shared cross-layer attention subspace**?

## Part 2 — SOP-25 x SOP-27 Peel of the W7-A `V=512` `Muon_shell` PTQ Surprise!
In W5-A (`V=32`), `Muon_shell` slashed full 4-bit PTQ KL `3.94x`. Yet in W7-A (`V=512`), `Muon_shell` had the **HIGHEST** full-4b PTQ KL (`0.01439` vs `AdamW_std 0.00664`, `Muon_std 0.00941`), while `Cathedral5` lowered KL on every cell (`4/4` cells, cutting `Muon_std` `-41%` to `0.00555`)!

Run the **4-Test False-Bedrock Sieve (`T1`–`T4`)** directly on the W7-A `V=512, d=64, L=4` 2x2 models (2 seeds):
- **`T1` (Clean Sharpness / Fisher Temperature / Capacity Confound):**
  - Report clean `val_ce`, `val_acc`, `4b_acc`, mean logit norm `||z||`, softmax entropy `H(p)`, and **exact logit MSE `E[||z_q - z_clean||^2]`** vs **KL** across all 4 cells (`AdamW_std`, `AdamW_shell`, `Muon_std`, `Muon_shell`)!
  - Check **per-layer PTQ ablation** (quantize ONLY layer `0`, `1`, `2`, `3`, or `lm_head` to 4-bit one at a time!) — WHICH exact layer/tensor (`L0`, `L1`, `L2`, `L3`, `embed`, `lm_head`) causes `Muon_shell`'s `0.01439` KL spike?!
- **`T2` (Spectrum / Crest-Factor / Dyadic-Rotation Metric Swap):**
  - Measure per-layer weight **effective rank `r_eff`**, **Frobenius energy `||W||_F`**, **max-to-RMS crest factor `max|W|/rms(W)`**, and **4-bit quantization noise Frobenius energy `||W - Q_4(W)||_F^2`** across all 4 cells!
  - Test **Hadamard / orthogonal rotation PTQ** AND **group-wise / dyadic channel scaling** on the exact same 4 cells: does rotation rescue `Muon_shell`, OR is the extra KL intrinsic to higher-rank Frobenius energy / sharper logits / specific layer weight scale?
- **`T3` (Dual / Inversion Flip — Matched-CE & Matched-Norm Control):**
  - Train `Muon_shell` at matched logit norm / lr-tuned scale (e.g. half Muon LR or embedding norm sweep `||h_0|| in {0.5, 2.0, 4.0, 8.0}`) at `V=512`: does the `0.01439` KL spike vanish when `Muon_shell` isn't over-driven, revealing the **exact optimal embedding radius / LR law** for Muon at high `V/d`?!
- **`T4` (True-Bedrock Certificate or Open Boundary):**
  - Explicitly classify EVERY finding from Part 1 and Part 2 as `CERTIFIED_BEDROCK` (with exact quantitative witness) or `FALSE_BEDROCK_SUSPECT` / `OPEN_BOUNDARY`.

## Deliverables
1. Script: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/probe_w7b_swiglu_and_muon_peel.py`
2. JSON: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w7b_results.json` (3x R4 byte-identical PASS, 0 bare asserts!)
3. Peel Document (satisfies SOP-27): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W7A_SURPRISE_AND_SWIGLU_CIRCUIT.md`
4. Receipt (<=30 lines, write FIRST right after compute+report): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W7B.md`
