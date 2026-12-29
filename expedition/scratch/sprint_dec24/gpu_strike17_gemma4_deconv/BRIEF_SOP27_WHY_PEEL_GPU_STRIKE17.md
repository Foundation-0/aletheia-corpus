# SOP-25 x SOP-27 Recursive Why-Peel & False-Bedrock Sieve: `GPU_STRIKE17` (`Gemma-4-E4B-IT` Zero-FLOP Deconvolution)

Read-only analytical audit of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike17_gemma4_deconv/ASTRA_GPU_STRIKE17_GEMMA4_REPORT.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike17_gemma4_deconv/deliverable/` (plus cross-comparison with `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike16_balanced_release/SOP27_WHY_PEEL_GPU_STRIKE16.md`).
**ZERO GPU runs, ZERO edits to any audited/staged files.**

## Required Analysis (<= 45 lines total, dense exact numbers)
1. **Stage A -> Stage B Bare-Operator Comparison (Dory vs Gemma-4-E4B-IT):**
   Strip architecture jargon and express the exact common operator acting on both hybrid linear-attention/softmax Dory (`231` LUT4 projections, 4-pass cavity) and pure-attention + Per-Layer-Embedding + KV-sharing Gemma-4-E4B-IT (`95` LUT4 + `248` W8 projections, layers 24–41 reusing KV from 22/23). What changed structurally between the two architectures, and why did the same operator recover `20.6%–21.5%` WikiText-2 KL and `15.3%–18.3%` OOD KL at `0 B / 0 FLOPs` on Gemma-4-E4B-IT?
2. **Recursive "Why?" Peels on the 4 Empirical Surprises (with T1–T4 False-Bedrock Sieve):**
   - **Surprise 1 (Shared-Input `B1` Beat Per-Projection `B2`):** Why did pooling `(lambda_alpha, lambda_eta)` across projections sharing the same input matrix (`q/k/v`, `gate/up`) beat per-projection separate selection (`B2`, which changed 35/343 choices and dropped long WikiText KL reduction from `20.61%` to `19.96%`)? Quantify degrees-of-freedom / variance-bias trade-off directly from the receipts!
   - **Surprise 2 (Massive PPL Drop on WikiText-2 `-8.67` / `-11.26` vs Modest PPL Drop on Dory):** Apply the exact identity `ΔNLL_obs = KL(p‖q) + (r_q − r_p)` to Gemma-4-E4B-IT (`A`, `N`, `B1`, `B3`) directly from `audit.json`! Notice even the Matched Null `N` dropped WikiText-2 PPL (`95.209 -> 84.312` and `77.918 -> 69.471`) while blowing KL up `+83%` (`0.0646 -> 0.1181`)! Peel why `N` lowered PPL (remember `N` retained `B3`'s `norm.weight`!) and verify causally how much of `B3`'s PPL drop came from `norm.weight` vs the scale deconvolution!
   - **Surprise 3 (Single Regressing Window — GSM8K Window 0 `0.034755 -> 0.036830`):** Inspect the exact window-0 diagnostics in `results/` — why did 7/8 GSM8K windows, 8/8 WikiText-2, 32/32 long WikiText-2, and 8/8 ARC-C improve while GSM8K window 0 regressed by `+0.002075`?
   - **Surprise 4 (KV-Sharing Layers 24–41 & Margin Hinge `B3` Neutral on Greedy):** Why did `B3` (`gamma = 0.05`) win validation KL (`0.04411` vs `0.04420`) yet leave exact-16-token greedy matches unchanged (`3, 5`)? And how did KV-sharing (layers 24–41 reusing layers 22/23) interact with forward-marching scale deconvolution?
3. **Mandatory T1–T4 False-Bedrock Sieve Table** (`T1` prototype/cap/bug, `T2` basis/metric/repr, `T3` dual/quotient/inversion, `T4` `TRUE BEDROCK` vs `FALSE_BEDROCK_SUSPECT`) for Surprises 1–4.
4. **Top 2 Ranked Next `+EV` Experiments** (concrete hypothesis, bare operator, exact falsifiable kill gate, e.g., 3rd distinct architecture such as `LiquidAI/LFM3-1.7B` conv+attention or `Fast_dLLM_v2_1.5B` diffusion LLM to settle true cross-architecture universality, plus separating `norm.weight` vs scale-only null!).

Write the clean report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike17_gemma4_deconv/SOP27_WHY_PEEL_GPU_STRIKE17.md`
