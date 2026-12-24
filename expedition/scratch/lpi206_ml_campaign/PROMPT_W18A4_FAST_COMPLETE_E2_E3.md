# W18-A4: Fast, 100% COMPLETE `SiliQuant` `E2` (Equal-Bit & Isolated `Gate` vs `Value`) + `E3` (`EΓ` Full-Matrix Clipping) — `3× R4` Byte-Identical!

`W18-A3` uncovered a striking **task-dependent double dissociation** on Base `L24–27` (`G4/V2` beat uniform `G3/V3` on arithmetic `139/142` vs `136/142` and crushed `G2/V4` `130/142`, while `G2/V4` had LOWER prose KL `0.1745` vs `0.2340`!), **but timed out at 360s after 5 Base conditions because it ran all 28 layers & full-sequence `lm_head` on every condition!**

## Your Mission: 100% COMPLETE `E2` + `E3` on BOTH Base (`B`) and Instruct (`I`), Verified `3× R4` Byte-Identical!

### Mandatory Exact Zero-Approximation Speedups (Target: `<= 90 seconds` per FULL pass across BOTH `B` and `I`!)
Inspect `scripts/probe_w18a3_siliquant_e2_e3_full.py` FIRST to reuse the EXACT same pinned models, tokenizer, 12 held-out prose test passages, 4 disjoint calibration passages, 142 arithmetic prompts, and unsigned asymmetric `group_size=128` RTN quantizer (so Base `FP32` and `L24_27_G3_V3/G4_V2/G2_V4` numbers match `W18-A3`!). Then apply these exact speedups:
1. **Last-token-only `lm_head` on arithmetic:** After `model.norm(hidden_states)`, slice `last_h = hidden_states[batch_idx, last_pos, :]` (`shape (N, 1536)`) BEFORE projecting through `lm_head` (`(151936, 1536)`). Mathematically identical, `~15×` faster! Batch all 142 arithmetic prompts into `1` or `2` padded batches (right-padded with exact `last_pos = attention_mask.sum(dim=1) - 1` and proper `position_ids` / `attention_mask`, verified against unbatched FP32 to `< 1e-5`!).
2. **Exact Prefix-State Caching (`h_23` for ALL `L24–27` conditions, `h_26` for ALL `E3` `L27` conditions!):**
   - For BOTH the `12` prose test passages AND the `142` arithmetic prompts, run `embed + L0..L23` ONCE in FP32 and cache `(h_23, causal_mask, position_embeddings)`!
   - Every `L24–27` condition runs **ONLY `L24..L27 + norm + lm_head`** (`7×` faster — `< 2 seconds` per condition!).
   - Run `L24..L26` ONCE from `h_23` and cache `h_26`! Every `E3` `L27 W_down` condition runs **ONLY `L27 + norm + lm_head`** (`28×` faster — `< 0.7 seconds` per condition!).
   - Verify cached FP32 `L24..27` and cached FP32 `L27` match full 28-layer FP32 logits/NLL/accuracy to `< 1e-5` (and record max abs diff in JSON)!
3. **Smart Compact Full-28-Layer `ALL L0–27` Schedule (`6` + `3` = `9` full-28-layer passes/model):**
   - Because arithmetic uses last-token `lm_head` in 1–2 batches and prose is 1 batch of 12 passages (~64 tokens), even a full 28-layer forward takes ONLY `~4–6 seconds` on 6 CPU threads!
   - Verify timing of 1 full 28-layer pass first so you are 100% sure ALL conditions across BOTH `B` and `I` finish in **`<= 180 seconds`** per R4 run (well inside `--timeout-seconds 360` per pass and `--timeout 900` total!).
   - If you run `L6..27` cached from `h_5` for `MID4` (`L6,11,15,19`), even `MID4` skips `L0..L5`!

### Complete Condition List (MUST RUN EVERY SINGLE ONE ON BOTH `B` AND `I`!)
#### Part A — Isolated Single-Branch Sensitivity Probes (`L24–27`, cached from `h_23` — 4 fast forwards/model!)
Directly measure pure `Gate` vs pure `Value` quantization sensitivity WITHOUT changing the other branch:
1. `ISO_L24_27_G3_VFP32` vs `ISO_L24_27_GFP32_V3` (isolated 3-bit Gate vs isolated 3-bit Value!)
2. `ISO_L24_27_G2_VFP32` vs `ISO_L24_27_GFP32_V2` (isolated 2-bit Gate vs isolated 2-bit Value!)

#### Part B — Equal-Bit-Budget `E2` Allocations (`21` conditions / model — exact storage & metadata parity!)
- `FP32` baseline (full 28-layer + verify cached `h_23`/`h_26` parity!)
- **Late `L24–27` (cached from `h_23`, avg `3.0 bpw`):**
  `L24_27_G3_V3`, `L24_27_G4_V2`, `L24_27_G2_V4`, `L24_27_SURG_G4_24_26_V4_25_27`, `L24_27_INV_V4_24_26_G4_25_27`
- **Late `L24–27` (cached from `h_23`, avg `4.0 bpw` — NO 2-bit cliff!):**
  `L24_27_G4_V4`, `L24_27_G5_V3`, `L24_27_G3_V5`
- **Mid-Layer 4-Layer Control (`L6, L11, L15, L19`, avg `3.0 bpw`):**
  `MID4_G3_V3`, `MID4_G4_V2`, `MID4_G2_V4`
- **Full 28-Layer `L0–27` (`W_down` FP32):**
  `ALL_G3_V3`, `ALL_G4_V2`, `ALL_G2_V4`, `ALL_G4_V4`, `ALL_G5_V3`, `ALL_G3_V5`
- **Full 28-Layer `L0–27` (`W_down` also 4-bit, avg `4.0 bpw` across all 3 MLP matrices):**
  `ALL_D4_G4_V4`, `ALL_D4_G5_V3`, `ALL_D4_G3_V5`

#### Part C — Full-Matrix `E3` (`L27 down_proj`, ALL `70/70` Column Blocks, cached from `h_26`, 3-Bit & 2-Bit!)
Compute exact full-vocabulary FP32 Grams ONCE per model (`~4.2s` each):
- $G_E = E^\top E \in \mathbb{R}^{1536\times 1536}$, $G_{E\Gamma} = \Gamma E^\top E \Gamma \in \mathbb{R}^{1536\times 1536}$.
For BOTH `bits = 3` and `bits = 2`, select per-128-column-block clip $\alpha_b \in \{0.65, 0.70, 0.75, 0.80, 0.85, 0.90, 0.95, 1.00\}$ (ALL `70` blocks!) under all 5 objectives:
1. `RTN_MAX` ($\alpha_b \equiv 1.0$),
2. `FROB_MSE` ($\arg\min_\alpha \|\Delta W_b\|_F^2$),
3. `RAW_E_GRAM` ($\arg\min_\alpha \mathrm{tr}(\Delta W_b^\top G_E \Delta W_b)$),
4. `GAIN_EGAMMA_GRAM` ($\arg\min_\alpha \mathrm{tr}(\Delta W_b^\top G_{E\Gamma} \Delta W_b)$),
5. `ACT_EGAMMA_CAL` ($\arg\min_\alpha \mathrm{tr}((\Delta W_b D_{x,b})^\top G_{E\Gamma} (\Delta W_b D_{x,b}))$ using `x_rms` from the 4 disjoint calibration passages!).
Evaluate ALL `2 × 5 = 10` quantized `L27 W_down` matrices on the **disjoint 12-passage held-out prose test split** (`test_kl_nats`, `test_nll`, `test_ppl`, `test_top1_agree`) + **142-prompt clean arithmetic** (`correct/142`, per-panel accuracy, mean margin, mean abs margin shift), and log exact block-selection disagreement counts (`GAIN_EGAMMA` vs `FROB` vs `RAW_E`)!

## Mandatory Verification & Outputs
1. Confirm `0` bare `assert`s via `ast` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/probe_w18a4_siliquant_e2_e3_complete.py`.
2. Run **`3× R4` guarded parity** (`-I -B`, `-I -O -B`, `-I -B -W error`) via `host_resource_guard.py --exec --min-mem-gib 12 --timeout-seconds 360 -- ...` (NO `--require-gpu-idle`, timings excluded from hashed JSON), confirming **byte-identical SHA-256 across all 3 runs**!
3. Write:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/probe_w18a4_siliquant_e2_e3_complete.py`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w18a4_results.json`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W18A4_SILIQUANT_COMPLETE.md` (complete Base & Instruct tables for Isolated, E2, and E3; recursive `SOP-25 × SOP-27` Why-Peel explaining the Prose-vs-Arithmetic Double Dissociation if it replicates across `I` and `4.0 bpw`!; full `T1–T4` False-Bedrock Sieve Table with strict Law-4 tags!)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18A4_SILIQUANT_COMPLETE.md` (**strictly `<=20` lines**, `3× R4` SHA-256, `0` bare asserts, exact Isolated + E2 + E3 headline numbers on BOTH `B` and `I`, and `T4` verdicts).
4. Ensure ZERO background Python processes remain alive on exit!
