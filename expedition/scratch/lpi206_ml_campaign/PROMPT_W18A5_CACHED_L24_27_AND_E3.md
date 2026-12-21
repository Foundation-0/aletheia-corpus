# W18-A5: COMPLETE `3× R4` Execution — Isolated `Gate`-vs-`Value` + `L24–27` Equal-Bit `E2` + Full-Matrix `L27` `E3` (`EΓ` Clipping) on Base & Instruct

`W18-A4` already proved that prefix caching from `h_23` and `h_26` has **bit-exact `0.0` difference** on BOTH prose and arithmetic! It ONLY aborted because we added an unnecessary unbatched-vs-batched `1e-5` check (normal FP32 GEMM batch-order diff was `9.6e-5`).

## Hard Rules (Zero Bailouts, Fast & Bit-Exact!)
1. **NO unbatched arithmetic loop!** Use ONE fixed, deterministic batched forward path (`batch_size=32` for the `142` arithmetic prompts with last-token-only `lm_head`, and `batch_size=12` for the `12` held-out prose test passages — PLUS `batch_size=4` for the `4` disjoint calibration passages) identically across `FP32` and ALL quantized conditions!
2. **NO `< 1e-5` unbatched-vs-batched abort!** Only check that cached `h_23` / `h_26` FP32 reproduces batched full-model FP32 logits to `< 1e-5` (which `W18-A4` ALREADY proved is `0.0`!).
3. Reuse the EXACT model snapshots, tokenizer, `12` prose test passages, `4` calibration passages, `142` arithmetic prompts, and unsigned asymmetric `group_size=128` RTN quantizer from `scripts/probe_w18a4_siliquant_e2_e3_complete.py`.
4. Script path: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/probe_w18a5_siliquant_cached_suite.py` (`0` bare `assert`s via `ast`).
5. Guard every run via `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --timeout-seconds 360 -- ...` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`, NO `--require-gpu-idle`, 6 intra-op threads, 1 inter-op thread, `torch.use_deterministic_algorithms(True)`).

## Complete Experimental Suite (MUST RUN EVERY CONDITION ON BOTH BASE `B` AND INSTRUCT `I`!)
For each model (`B`, then `I` sequentially — load once, cache `h_23` & `h_26` from batched FP32, run all conditions in-memory restoring original weights after each condition, then free model!):

### Part 1 — `FP32` Baseline & Cache Verification
- Compute batched `FP32` reference on the `12` held-out prose passages (`P_FP32`, `NLL_FP32`, `PPL_FP32`, `argmax_FP32`) and `142` clean arithmetic prompts (`correct/142`, `D_ADD/36`, `D_SUB/35`, `W_ADD/36`, `W_SUB/35`, `mean_margin`).
- Verify cached `h_23` and `h_26` FP32 match full batched FP32 (`max_diff < 1e-5`).

### Part 2 — Isolated Single-Branch Sensitivity (`L24–27`, cached from `h_23`, `4` conditions/model!)
Directly isolate pure `Gate` sensitivity vs pure `Value` sensitivity with the OTHER branch untouched at FP32:
1. `ISO_L24_27_G3_VFP32`
2. `ISO_L24_27_GFP32_V3`
3. `ISO_L24_27_G2_VFP32`
4. `ISO_L24_27_GFP32_V2`

### Part 3 — Strictly Equal-Bit-Budget `L24–27` Allocations (`E2`, cached from `h_23`, `8` conditions/model!)
- **6-bit pair (`avg 3.0 bpw` on `Gate+Up`):**
  5. `L24_27_G3_V3` (`L24..27`: `G=3, V=3`)
  6. `L24_27_G4_V2` (`L24..27`: `G=4, V=2`)
  7. `L24_27_G2_V4` (`L24..27`: `G=2, V=4`)
  8. `L24_27_SURG_G4_24_26_V4_25_27` (`L24,26`: `G=4,V=2`; `L25,27`: `G=2,V=4`)
  9. `L24_27_INV_V4_24_26_G4_25_27` (`L24,26`: `G=2,V=4`; `L25,27`: `G=4,V=2`)
- **8-bit pair (`avg 4.0 bpw` — NO 2-bit cliff!):**
  10. `L24_27_G4_V4` (`L24..27`: `G=4, V=4`)
  11. `L24_27_G5_V3` (`L24..27`: `G=5, V=3`)
  12. `L24_27_G3_V5` (`L24..27`: `G=3, V=5`)

### Part 4 — Full-Matrix `L27 down_proj` Clip Calibration (`E3`, ALL `70/70` Column Blocks, cached from `h_26`, `10` conditions/model!)
Compute exact full-vocabulary FP32 Grams ONCE per model (`~4.2s`):
- $G_E = E^\top E \in \mathbb{R}^{1536\times 1536}$, $G_{E\Gamma} = \Gamma E^\top E \Gamma \in \mathbb{R}^{1536\times 1536}$.
Capture `L27 down_proj` input activation RMS norms `x_rms` (length `8960`) on the `4` **disjoint calibration passages**.
For BOTH `bits = 3` and `bits = 2`, select per-128-column-block common clip $\alpha_b \in \{0.65, 0.70, 0.75, 0.80, 0.85, 0.90, 0.95, 1.00\}$ across **ALL 70 column blocks** (zero extra stored bits!) under all 5 objectives:
1. `RTN_MAX` ($\alpha_b \equiv 1.0$),
2. `FROB_MSE` ($\arg\min_\alpha \|\Delta W_b\|_F^2$),
3. `RAW_E_GRAM` ($\arg\min_\alpha \mathrm{tr}(\Delta W_b^\top G_E \Delta W_b)$),
4. `GAIN_EGAMMA_GRAM` ($\arg\min_\alpha \mathrm{tr}(\Delta W_b^\top G_{E\Gamma} \Delta W_b)$),
5. `ACT_EGAMMA_CAL` ($\arg\min_\alpha \mathrm{tr}((\Delta W_b D_{x,b})^\top G_{E\Gamma} (\Delta W_b D_{x,b}))$).
Evaluate ALL `10` quantized `L27 W_down` matrices on the **disjoint 12-passage held-out prose test split** (`test_kl_nats`, `test_nll`, `delta_nll`, `test_ppl`, `test_top1_agree`) + **142-prompt clean arithmetic** (`correct/142`, per-panel accuracy, `mean_margin`, `mean_abs_margin_shift`)! Also log exact block-selection disagreement counts (`GAIN_EGAMMA` vs `FROB` vs `RAW_E`, and mean chosen $\alpha_b$ per method).

## Mandatory `3× R4` Parity & Deliverables
1. Run `probe_w18a5_siliquant_cached_suite.py` **3 times** under `-I -B`, `-I -O -B`, and `-I -B -W error` (via `host_resource_guard.py --exec --min-mem-gib 12 --timeout-seconds 360`, excluding timings from hashed JSON) and verify **byte-identical SHA-256 across all 3**!
2. Write:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/probe_w18a5_siliquant_cached_suite.py`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w18a5_results.json`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W18A5_SILIQUANT_CACHED.md` (complete Base & Instruct tables for Isolated, E2 3bpw & 4bpw, and E3 3-bit & 2-bit; deep `SOP-25 × SOP-27` Why-Peel explaining the exact Gate-vs-Value prose vs arithmetic sensitivity physics + `EΓ` vs Frobenius verdict; complete `T1–T4` False-Bedrock Sieve Table!)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18A5_SILIQUANT_CACHED.md` (**strictly `<=20` lines**, exact `3× R4` SHA-256, `0` bare asserts, headline Isolated + E2 + E3 KL/PPL/arithmetic numbers on BOTH `B` and `I`, and `T4` verdicts).
3. Ensure ZERO background Python processes remain alive on exit!
