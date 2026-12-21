# W18-A5C — Fast 10×-Accelerated Single-Model Cached SiliQuant Suite (BOTH B & I, True 3× R4 Parity + Extended 0.35–1.00 2-Bit Grid)

## Objective
`W18-A5B` hit its 600s guard during `B` (`B FP32` took `134.9s` + `~450s` for cached passes) AND discovered a major finding: `W18-A5`'s 2-bit `L27 W_down` grid actually stopped at a floor of **`0.65`** (explaining why `70/70` blocks pinned at `0.65`!).

Your job is to optimize the pure redundant compute in `scripts/probe_w18a5b_single_model_cached.py` so **each single-model run (`B` or `I`) finishes in `<= 150s`**, and complete **BOTH `B` and `I`** to **true `3× R4` byte-identical parity** (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s) for Section 7 of our headline interpretability paper!

## Working Directory & Guard Rules
- Campaign dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign`
- Existing script: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/probe_w18a5b_single_model_cached.py`
- Guard command (CPU-only, NO `--require-gpu-idle`, GPU0 is `GPU_NEEDS_RESET`):
  `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 --timeout-seconds 600 -- $HOME/.venvs/aletheia-gpu/bin/python3 <flags> scripts/probe_w18a5c_fast_cached.py --model <B|I> --out <path>`
- **NEVER** run `B` and `I` in parallel (strictly sequential — 1 heavy process at a time!).
- **NEVER** write to `/tmp` and **NEVER** use bare `assert`s (`0` AST bare asserts!).

## Mandatory Algorithmic Speedups (Zero Approximation, Exact Bit-Faithful Output!)
Inspect `scripts/probe_w18a5b_single_model_cached.py` first to see where time goes, then build `scripts/probe_w18a5c_fast_cached.py`:
1. **Last-token `lm_head` slicing on arithmetic:** On the `142` arithmetic prompts, apply `final_norm` + `lm_head` (`[142, 896] @ [896, 151936]`) **ONLY to the single final scored token position of each prompt**, NEVER to all prompt prefix tokens!
2. **Exact cached `h_26` shortcut for `E3` (`L27 W_down`):** Since `E3` ONLY modifies `L27 W_down`, start `E3` forward passes strictly from cached `L27` MLP input (or cached `h_26` + cached `L27` attention output + cached `SiLU(g_27) ⊙ v_27`!!). WAIT A SECOND — THINK ABOUT THAT:
   - **`L27` MLP output is literally `W_down @ a_27`, where `a_27 = SiLU(W_gate h_norm) ⊙ (W_up h_norm)` DOES NOT CHANGE AT ALL ACROSS ALL `E3` CONDITIONS!!**
   - Caching `a_27` (`[N_tok, d_ff]`) + `resid_before_mlp27` (`[N_tok, d_model]`) makes EVERY `E3` condition literally **ONE single matrix multiply `a_27 @ W_down_q.T` + `final_norm` + `lm_head`** — taking **`< 1.5 seconds` per `E3` condition** instead of running full layers, with **exact `0.0` drift** (verify `0.0` or `< 1e-6` against full `L27` forward once per model)!
3. **Reuse cached `G_E = E^T E` and `G_EG = Γ E^T E Γ` ONCE per model** and vectorize block clip selection cleanly.
4. **Skip duplicate forward passes when two `E3` objectives pick the EXACT same 70-block `α` vector** (record `"identical_alpha_to"` and copy exact metrics while confirming `α` vector equality!).
5. **Verify exact parity against `W18-A5` on Base (`B`)** across the shared `B` conditions (report max abs diff!).

## Complete Experimental Matrix (Run for BOTH `B` and `I`!)
1. **`FP32` baseline** (prose KL=0, NLL, PPL, logit norm `||z||_2`, mean entropy `H(p)`, mean `max p`; `142` arithmetic prompts: `D_ADD`, `D_SUB`, `W_ADD`, `W_SUB`, mean margin).
2. **Isolated `L24–27` (`4` conditions):** `ISO_L24_27_G3_VFP32`, `ISO_L24_27_GFP32_V3`, `ISO_L24_27_G2_VFP32`, `ISO_L24_27_GFP32_V2`.
3. **Equal-bit `E2` `L24–27` (`8` conditions):**
   - `3.0 bpw`: `G3_V3`, `G4_V2`, `G2_V4`, `SURG_G4_24_26_V4_25_27`, `INV_V4_24_26_G4_25_27`.
   - `4.0 bpw`: `G4_V4`, `G5_V3`, `G3_V5`.
4. **`E3` (`L27 W_down`, `70/70` blocks) — 3-bit (`0.65..1.00` step `0.05`):**
   - `RTN_MAX`, `FROB_MSE`, `RAW_E_GRAM`, `GAIN_EGAMMA_GRAM`, `ACT_EGAMMA_CAL` (+ logit norm `||z||_2`, entropy `H(p)`, mean `max p`!).
5. **`E3` (`L27 W_down`, `70/70` blocks) — 2-bit Legacy (`0.65..1.00` step `0.05`) AND Extended (`0.35..1.00` step `0.05`):**
   - `RTN_MAX`, `FROB_MSE`, `RAW_E_GRAM`, `GAIN_EGAMMA_GRAM`, `ACT_EGAMMA_CAL` on BOTH legacy `0.65..1.00` AND extended `0.35..1.00` (so we see BOTH exact continuity with `W18-A5` AND the TRUE unconstrained 2-bit optimum below `0.65`, plus whether `GAIN_EGAMMA_GRAM` separates from `FROB_MSE` once freed from the `0.65` wall!!).

## Mandatory `3× R4` Byte-Identical Verification
Run sequentially:
1. AST check `0` bare `assert`s on `scripts/probe_w18a5c_fast_cached.py`.
2. **Base (`B`)** `3× R4`: `-I -B` (`w18a5c_B_r1.json`), `-I -O -B` (`w18a5c_B_r2.json`), `-I -B -W error` (`w18a5c_B_r3.json`) -> verify **3/3 byte-identical SHA-256**!
3. **Instruct (`I`)** `3× R4`: `-I -B` (`w18a5c_I_r1.json`), `-I -O -B` (`w18a5c_I_r2.json`), `-I -B -W error` (`w18a5c_I_r3.json`) -> verify **3/3 byte-identical SHA-256**!
4. Merge into `w18a5c_results_complete.json`.

## Output Files
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/probe_w18a5c_fast_cached.py`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w18a5c_results_complete.json`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W18A5C_COMPLETE.md` (full `B` + `I` tables, `0.35..1.00` unconstrained 2-bit breakthrough, `2^{-2b}` bit-convexity analysis, `INV` vs `SURG` comparison, `ACT_EGAMMA_CAL` logit-norm/entropy verdict, and full `T1–T4` false-bedrock sieve!)
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18A5C_COMPLETE.md` (strictly **`<= 18 lines`**: `B` & `I` `3× R4` SHA-256s, wall time per run, key `B` & `I` numbers across Isolated / E2 / E3 3b & 2b extended `0.35..1.00`, entropy/norm verdict, and T4 summary!)
