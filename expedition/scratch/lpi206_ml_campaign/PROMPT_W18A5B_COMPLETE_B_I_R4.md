# W18-A5B — Complete Cached SiliQuant Suite (BOTH Base B & Instruct I, True 3× R4 Parity) + Deep Mechanism Peel

## Objective
`W18-A5` (`scripts/probe_w18a5_siliquant_cached_suite.py`) completed **Base (`B`)** FP32, Isolated (`G3/V3/G2/V2`), E2 (`3.0 bpw` & `4.0 bpw`), E3 `3-bit` (all 5), and E3 `2-bit` (`RTN_MAX`, `FROB_MSE`, `RAW_E_GRAM`), but timed out at `360s` just before `B 2-bit GAIN_EGAMMA_GRAM` / `ACT_EGAMMA_CAL` and never reached **Instruct (`I`)**.

Your job is to finish **BOTH `B` and `I` completely** with **true `3× R4` byte-identical parity** (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s) and write a complete, honest `SOP-25 × SOP-27` layer peel + compact receipt.

## Working Directory & Existing Files
- Campaign dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign`
- Existing script: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/probe_w18a5_siliquant_cached_suite.py` (195 lines)
- Existing partial results/report: `w18a5_results.json`, `SOP27_WHY_PEEL_W18A5_SILIQUANT_CACHED.md`, `RECEIPT_W18A5_SILIQUANT_CACHED.md`
- Guard & Python:
  - Always run PyTorch CPU-only via `$HOME/.venvs/aletheia-gpu/bin/python3` wrapped in `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 --timeout-seconds 600 -- ...`
  - Env: `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`
  - **DO NOT** pass `--require-gpu-idle` (GPU0 is in `GPU_NEEDS_RESET` state; CPU-only!).
  - **NEVER** write anything to `/tmp`.
  - **NEVER** use bare `assert` in any Python file (use explicit `if not cond: raise RuntimeError(...)`).

## Required Engineering Fix (Make Single-Model Runs Fast & Deterministic)
1. Inspect `scripts/probe_w18a5_siliquant_cached_suite.py` and see what consumed the `360s` on `B`.
2. Create `scripts/probe_w18a5b_single_model_cached.py` supporting `--model {B,I} --out <json_path>`:
   - Preserve the **EXACT** model IDs, cached prefix (`h_23`, `h_26`, verify `0.0` drift vs uncached), held-out prose corpus, `142`-prompt clean arithmetic suite, quantization function, block layout (`70/70` blocks on `L27 W_down`), and `0.50..1.00` (step `0.05`) `α` grid so `B` reproduces `W18-A5`'s measured conditions!
   - Optimize ONLY pure redundant computation (e.g., compute `G_E = E^T E` and `G_EG = Γ E^T E Γ` ONCE per model instead of recomputing per bitwidth/objective; vectorize the 11-point `α` grid Gram evaluation across blocks; free intermediate tensors cleanly; avoid redundant forward passes when two objectives pick the exact same `α` vector across all 70 blocks — just verify exact equality of the `α` vector and record `"identical_alpha_to"` while still evaluating independently if any single block differs!).
   - Also record for **`E3` (`L27 W_down` 3-bit & 2-bit)** the **held-out prose logit-norm / mean predictive entropy / softmax temperature proxy** (mean `||z||_2`, mean entropy `H(p)`, mean top-1 probability `max p`) for `FP32`, `RTN_MAX`, `FROB_MSE`, `RAW_E_GRAM`, `GAIN_EGAMMA_GRAM`, `ACT_EGAMMA_CAL` so we can directly test WHY `ACT_EGAMMA_CAL` lowered NLL/PPL below FP32 (`28.98` vs `29.93`) while increasing KL (`0.0500`)!
   - Also compute the **2-bit fine-grid (`0.55..0.75` step `0.01`) `α` selection disagreement counts** (`FROB_MSE` vs `RAW_E_GRAM` vs `GAIN_EGAMMA_GRAM` vs `ACT_EGAMMA_CAL`) AND evaluate if `GAIN_EGAMMA_GRAM` separates from `FROB_MSE` on the fine grid (fast — only 1–2 extra cached `L27` forward passes if they differ!).
   - Target wall time: **`<= 180s` per single-model run** (`B` or `I`).

## Required Verification (`3× R4` Byte-Identical Parity for BOTH Models)
Run sequentially (NEVER overlap `B` and `I` — only 1 heavy process at a time!):
1. AST-verify `0` bare `assert`s in `scripts/probe_w18a5b_single_model_cached.py`.
2. Run **Base (`B`)** `3× R4`:
   - Pass 1: `-I -B` -> `w18a5b_B_r1.json`
   - Pass 2: `-I -O -B` -> `w18a5b_B_r2.json`
   - Pass 3: `-I -B -W error` -> `w18a5b_B_r3.json`
   - Verify all 3 SHA-256 hashes are **byte-identical**! Check parity against `W18-A5` already-measured `B` numbers (report max abs diff).
3. Run **Instruct (`I`)** `3× R4`:
   - Pass 1: `-I -B` -> `w18a5b_I_r1.json`
   - Pass 2: `-I -O -B` -> `w18a5b_I_r2.json`
   - Pass 3: `-I -B -W error` -> `w18a5b_I_r3.json`
   - Verify all 3 SHA-256 hashes are **byte-identical**!
4. Merge `B` and `I` deterministically into `w18a5b_results_complete.json` (plus SHA-256 receipt). Clean up duplicate `r2`/`r3` JSONs only after recording all 3 hashes (or keep `w18a5b_B_r1.json` & `w18a5b_I_r1.json` and `w18a5b_results_complete.json`).

## Required Deep `SOP-25 × SOP-27` Analysis (`SOP27_WHY_PEEL_W18A5B_COMPLETE.md`)
Include full `B` + `I` tables (FP32, Isolated 3b/2b, E2 3bpw & 4bpw, E3 3b & 2b + fine-grid 2b + entropy/logit-norm diagnostics) and peel these 4 concrete questions through the **T1–T4 false-bedrock sieve**:
1. **Prose-vs-Arithmetic Double Dissociation Replication (`B` vs `I`):** Does `ISO_GFP32_V2` hurt prose KL more than `ISO_G2_VFP32` while preserving/boosting arithmetic margin in **Instruct (`I`)** too? Does `G4/V2` beat `G3/V3` and `G2/V4` on clean arithmetic in `I`?
2. **`2^{-2b}` Bit-Convexity Barrier (`2.125×` / `4:1` Sensitivity Law):** Compute exact empirical additivity ratio `KL(G4/V2) / (KL(ISO_V2) + KL_est(G4))` and `KL(G2/V4) / (KL(ISO_G2) + KL_est(V4))` for `B` and `I`. Test whether `(b+1, b-1)` loses on prose KL strictly because prose branch sensitivity is near `1:1` (`< 4:1`) while arithmetic exceeds the threshold via opposite-signed `Value 27` brake vs `Gate` switch!
3. **`INV` (`G4` on `L25,27`) vs `SURG` (`G4` on `L24,26`):** Does `INV` beat `SURG` in **Instruct (`I`)** as well as `B`? Does that falsify naive even/odd layer splitting in favor of protecting `Gate 27` over `Value 27`?
4. **`E3` (`L27 W_down`) Clipping Rescue & NLL-vs-KL Shrinkage Paradox:** Compare `RTN_MAX` vs `FROB_MSE` vs `RAW_E_GRAM` vs `GAIN_EGAMMA_GRAM` vs `ACT_EGAMMA_CAL` at 3-bit and 2-bit on BOTH `B` and `I`. Use the measured logit norm `||z||_2` & predictive entropy `H(p)` to prove or falsify whether `ACT_EGAMMA_CAL` lowered NLL below FP32 via output-scale damping (temperature regularization) rather than faithful FP32 approximation!

## Output Files
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/probe_w18a5b_single_model_cached.py`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w18a5b_results_complete.json`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W18A5B_COMPLETE.md`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18A5B_COMPLETE.md` (strictly **`<= 18 lines`** with `B` & `I` `3× R4` SHA-256s, key `B` & `I` numbers for Isolated, E2 3/4bpw, E3 3b/2b, entropy/norm verdict, and T4 summary!)
