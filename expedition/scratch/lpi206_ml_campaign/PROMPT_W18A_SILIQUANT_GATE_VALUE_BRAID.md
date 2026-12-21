# W18-A (Peel 10 / SOP-22b Braid): `SiliQuant` Branch-Aware Asymmetric `Gate`-vs-`Value` + `RΓ` Calibration + Exact `Value 27` Interval Verification

You are executing a rigorous, falsifiable **CPU-only PyTorch experiment** (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`, wrapped via `host_resource_guard.py --exec --min-mem-gib 12 --timeout-seconds 480`, NO `--require-gpu-idle`, deterministic single/fixed-thread CPU execution matching `probe_w16a_superadditive_synergy_peel8.py` and `probe_w17a_value27_brake_peel9.py` so `3× R4` `-I -B`, `-I -O -B`, `-I -B -W error` produces byte-identical JSON!).

## Motivation (Direct `SOP-22b` Braid of `W17-C` Theory + `SiliQuant`)
`W17-C` (`SOP27_WHY_PEEL_W17C_E1_E3_BEDROCK.md`) derived three concrete, strictly falsifiable hypotheses directly from the SwiGLU `Gate`/`Value` asymmetry and final-layer RMSNorm geometry:

1. **Experiment E1 — Exact Empirical Test of `W17-C`'s Final-Layer Affine-Segment Interval Theorem (`Value 27`):**
   - On BOTH `Qwen2.5-1.5B` Base (`B`) and Instruct (`I`) (exact same `n=150` `WORD_SUB` swaps as `W16-A`/`W17-A`), interpolate ONLY `Value 27` at fixed full `y_27` across $t \in \{0.0, 0.25, 0.5, 0.75, 1.0\}$ where $t=0$ is clean `Value 27` (`63/75` wins) and $t=1$ is live `Value 27` (`30/48` wins): $h(t) = h_0 + t u$.
   - Verify `W17-C`'s exact zero-forward predictions:
     * Every one of the `30/48` shared wins persists at ALL 5 grid points (`0` interior losses!).
     * Zero target "win $\to$ loss $\to$ win" or "loss $\to$ win $\to$ loss" violations outside the `9/10` predicted candidate indices (`w17c_peel8_deep_theory/analysis.json → derived.<model>.controls.last_affine_segment_ideal_bounds`)!
     * Exact win curve at `t = 0, 0.25, 0.5, 0.75, 1.0`, checking whether target win count is monotone AND testing if ANY of the `9/10` candidate indices actually show interior-only wins!
2. **Experiment E2 — Equal-Bit-Budget Asymmetric `Gate` vs `Value` Quantization (`SiliQuant` Unlock #1!):**
   - Test fake/simulated per-group symmetric/asymmetric RTN quantization (`group_size=128`) on `Qwen2.5-1.5B` Base (`B`) and Instruct (`I`) — **purely weight-only quantization on the MLP matrices `(W_gate, W_up, W_down)`** — at **STRICTLY EQUAL TOTAL BIT BUDGET** across two regimes:
     * **Regime 2A (Late-Circuit `L24–27` Targeted Quantization — fast & surgical!):**
       Compare equal-average-bit allocations across `L24–27` (`W_gate` and `W_up` have identical shapes `(8960, 1536)` so `(b_gate, b_up)` with `b_gate + b_up = 6` has **EXACT BIT PARITY**!):
       - `FP32` baseline
       - **Uniform `G3 / V3`** (3-bit Gate, 3-bit Value — total 6 bits/pair)
       - **Gate-Heavy `G4 / V2`** (4-bit Gate, 2-bit Value — total 6 bits/pair)
       - **Value-Heavy `G2 / V4`** (2-bit Gate, 4-bit Value — total 6 bits/pair)
       - **Mixed Surgical `G4@L24,26 + V4@L27` vs Inverted `V4@L24,26 + G4@L27`** (same exact average 3 bits/weight across `L24–27`, protecting `Gate 24/26` + `Value 27` vs the exact opposite!)
       - Also test `b_gate + b_up = 8` (`G4/V4` uniform vs `G5/V3` vs `G3/V5`)!
     * **Regime 2B (Full-Network All-28-Layers `L0–27` Equal-Bit Budget!):**
       Compare across ALL 28 layers (`L0–27`, exact equal bits/parameter!):
       - `G3 / V3` (uniform 3-bit)
       - `G4 / V2` (Gate-protected 4/2)
       - `G2 / V4` (Value-protected 2/4)
       - `G4 / V4` vs `G5 / V3` vs `G3 / V5`!
   - **Held-Out Evaluation Suite (BOTH real language modeling AND margin/arithmetic tasks — NO cherry-picking!):**
     1. **Held-out general English / technical prose next-token NLL (perplexity) and KL-divergence vs FP32** across a fixed, deterministic, multi-domain held-out text corpus (e.g., 16 diverse non-arithmetic passages — code, math exposition, history, science prose, ~100–150 tokens each, strictly fixed in script, NO arithmetic leakage!).
     2. **Held-out arithmetic clean accuracy & mean log-odds margin degradation** on the 4-panel clean arithmetic benchmark (`D ADD`, `D SUB`, `W ADD`, `W SUB`, `n=144` prompts).
     3. **Swapped-order & random-layer null control** (e.g., `G4/V2` on random 4 layers vs `L24–27`)!
3. **Experiment E3 — `RΓ` Gain-Weighted Head Sensitivity vs Raw `R` vs Naive Frobenius MSE (`SiliQuant` Unlock #2!):**
   - Compute the exact weight-perturbation output logit error $\|\Delta \ell\|_2$ and KL-divergence vs FP32 when quantizing **`W_down` of Layer 27** (`L27`, where `W_down` writes directly into final RMSNorm $\Gamma$ and head $E$!) at 3-bit (`group_size=128`) under three equal-bit-budget quantization-scale selection rules (grid-search clip factor $\alpha \in \{0.70, 0.75, ..., 1.00\}$ per channel/group — zero extra stored bits!):
     1. **Naive Frobenius MSE** ($\min_\alpha \|W - \hat W\|_F^2$),
     2. **Raw Unembedding `R`-weighted MSE** ($\min_\alpha \|E(W - \hat W)\|_F^2$ on top/vocab readout),
     3. **Gain-Weighted `EΓ` (RMSNorm-scaled readout) MSE** ($\min_\alpha \|E\Gamma(W - \hat W)\|_F^2$ — plus activation-weighted `EΓ \Delta W X` on a separate calibration split, evaluated strictly out-of-sample on the held-out passages!).
   - Compare held-out KL-divergence and NLL delta against FP32! If `EΓ`-weighted clipping fails to beat naive MSE or raw `E`-weighted clipping on held-out text, report **`FALSIFIED / FALSE_BEDROCK_SUSPECT`** honestly!

## Hard Engineering & Verification Rules
- Inspect `scripts/probe_w16a_superadditive_synergy_peel8.py` and `scripts/probe_w17a_value27_brake_peel9.py` first to reuse exact local HF cache model paths (`HF_HUB_OFFLINE=1`), exact deterministic CPU settings (`torch.use_deterministic_algorithms`, fixed thread count), and clean fast batching so ONE full run takes `<= 2.5 minutes` (so all 3 R4 runs fit easily inside `--timeout 900`!).
- **CRITICAL RUNTIME BUDGET:** Keep total single-pass runtime `<= 150 seconds` by loading `B` once, running `E1`+`E2`+`E3` in-memory (mutating & restoring only the quantized tensors via saved state dict slices — NEVER reloading the model per condition!), freeing `B`, then loading `I` once and doing the same!
- **ZERO bare `assert`s** in `scripts/probe_w18a_siliquant_gate_value_braid.py` (`ast` check).
- Run **`3× R4` parity** (`-I -B`, `-I -O -B`, `-I -B -W error`) via `host_resource_guard.py --exec --min-mem-gib 12 --timeout-seconds 300`, verifying byte-identical JSON SHA-256 across all 3!
- Write:
  1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/probe_w18a_siliquant_gate_value_braid.py`
  2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w18a_results.json`
  3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W18A_SILIQUANT_GATE_VALUE_BRAID.md` (with full `T1–T4` False-Bedrock Sieve Table + honest pass/fail verdicts on H1, H2, H3!)
  4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18A_SILIQUANT_BRAID.md` (**strictly `<=20` lines**, exact `3× R4` SHA-256, exact KL/PPL/accuracy/interval numbers, `T4` verdicts).
- Ensure ZERO background Python processes remain alive on exit!
