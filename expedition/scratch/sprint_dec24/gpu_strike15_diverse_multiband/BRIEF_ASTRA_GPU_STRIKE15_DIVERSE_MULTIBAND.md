# GPU_STRIKE15: Diverse Multi-Domain Calibration (`T=16,384`), BF16 Teacher PPL Audit & Zero-FLOP Multi-Band Scale Deconvolution on `Dory-2.0-4B-SphereMap-v4-LUT4`

You are executing on a real NVIDIA RTX 3080 Laptop GPU (8 GiB VRAM, `SM_86`) via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`.
**STRICT WORKSPACE & HYGIENE RULES:**
- Write ALL code, logs, diagnostics, and reports under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike15_diverse_multiband/` (`deliverable/` for clean self-contained reproduction scripts + results + `README.md` + `SHA256SUMS`).
- **`WEIGHTS=0` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`:** NEVER save `.safetensors`, `.bin`, `.pt`, or `.pth` checkpoints inside `expedition/`. If (and ONLY if) ALL promotion kill gates `K-1..K-4` PASS, stage the complete folded safetensors checkpoint under `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/` (preserving tokenizer, config, modeling code if needed, upstream license/notice, model card, and `SHA256SUMS`) and verify **exact bit-for-bit reload invariance (`max_logit_diff == 0.0`)** from the staged disk directory! Otherwise do NOT write a checkpoint.
- **ALWAYS wrap every GPU run** via:
  `time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True HF_HUB_OFFLINE=1 python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --wait-seconds 600 --timeout-seconds 1800 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B <script>`
- Confirm clean GPU teardown at exit (`torch.cuda.memory_allocated() == 0`, `nvidia-smi < 50 MiB`).
- Do NOT modify the cached original `Dory-2.0-4B-SphereMap-v4-LUT4` or BF16 teacher files on disk (verify pre/post SHA-256 unchanged). `HF_HUB_OFFLINE=1` strictly — ZERO network downloads!

## Scientific Origin (`SOP-25` Inversion of Strike 14)
In Strike 14 (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike14_multiband_cascade/deliverable/`), zero-FLOP Multi-Band Per-Group FP16-Folded Cascade Deconvolution (`Arm 3`, updating ONLY existing `scales_f16` across all 231 mixer projections + 4-pass joint recurrent cavity, `0 B` extra, `-0.0208%` speed, `max_logit_diff = 0.0` RAM reload) achieved a massive KL & RMSE breakthrough:
- **WikiText-2 (ID):** KL `0.051950 -> 0.033791` (**`-34.95%`**), PPL `21.016 -> 20.918`, Top-1 `87.99% -> 89.60%` (`+1.61 pp`)
- **GSM8K (OOD #1):** KL `0.039431 -> 0.032861` (**`-16.66%`**, 8/8 windows!), Top-1 `93.36% -> 93.75%` (`+0.39 pp`)
- **ARC-Challenge (OOD #2):** KL `0.031822 -> 0.027142` (**`-14.71%`**), Top-1 `91.65% -> 92.24%` (`+0.59 pp`)
- **Layer 38 4-Pass RMSE:** crushed ~35% across all 4 passes (`12.39%->8.26%`, `24.58%->15.96%`, `20.51%->13.98%`, `10.53%->6.77%`), orthogonal residual `99.22% -> 74.06%`.

**THE EXACT `SOP-25` MYSTERY TO SOLVE FIRST:**
Despite cutting OOD KL by `-16.7%` (GSM8K) and `-14.7%` (ARC), Arm 3's raw PPL crept slightly UP (`GSM8K 5.1309 -> 5.1410`, `ARC 9.3441 -> 9.3594`), whereas **Arm 5 (Shuffled Garbage Null, `+44%` WORSE KL!) LOWERED GSM8K PPL to `5.1226`** and **Arms 1–2 (`+30%` WORSE ARC KL!) LOWERED ARC PPL to `9.299`**!
Two exact physical mechanisms can explain this — measure and separate BOTH cleanly:
1. **Hypothesis H1 (Teacher PPL & Logit Sharpness):** What is the **BF16 teacher's OWN PPL and mean logit std / entropy** on WikiText-2, GSM8K, and ARC-Challenge?! If `PPL(BF16)` on GSM8K/ARC is actually higher (or teacher logits are slightly sharper/overconfident), then restoring BF16 fidelity naturally increases logit sharpness while noise softens logits!
2. **Hypothesis H2 (Small Single-Domain Calibration Variance — `T=2,048` vs `G=48..192` groups):** Fitting `48` to `192` group scales per row on ONLY `8` adjacent WikiText-2 windows (`2,048` tokens -> `10.6` tokens/group in `down_proj`!) overfit WikiText-2's narrow token covariance (`-35%` ID KL vs `-16.7%` OOD KL!).

## Experimental Protocol (Fast, Exact, Zero Leakage)
### Step 0: Exact BF16 Teacher Audit & Local Offline Corpus Inventory
1. Compute and log the **EXACT BF16 teacher PPL, mean NLL, mean entropy, and mean logit RMS** on the EXACT Strike 14 evaluation splits (`WikiText-2 test`, `GSM8K test`, `ARC-Challenge test` — verifying identical token SHA-256 hashes!). Also compute the **exact quantization PPL gap** `|PPL(arm) - PPL(BF16)|` and `PPL(arm) - PPL(BF16)` for every arm!
2. Inspect ONLY already-cached offline datasets under `$HOME/.cache/huggingface/datasets/` and `$HOME/hf-datasets/` (ZERO network access, `HF_HUB_OFFLINE=1`!). Build a **strictly disjoint, balanced calibration corpus** of **`T = 16,384` tokens (`64` windows of `256` tokens)** drawn from:
   - Non-adjacent windows spanning the full `WikiText-2 raw train` split (strictly disjoint from `WikiText-2 test`), PLUS
   - Any other locally-cached *train* splits (e.g., `gsm8k train`? **NO — keep GSM8K 100% unseen OOD! NEVER touch `gsm8k train` OR `arc train`!!** Only use general-purpose text/code/encyclopedic train corpora if cached locally, e.g. `wikitext-103 train`, `c4`, `fineweb`, `openwebtext`, `pile`, `code` — and if only `wikitext-2 train` is cached locally, draw 64 well-spaced non-adjacent windows spanning the entire `~2.4M`-token `wikitext-2 raw train` split!). **CRITICAL INTEGRITY RULE:** `GSM8K` (train & test) and `ARC` (train & test) MUST remain **100% UNSEEN OOD**! Verify ZERO n-gram/substring overlap between calibration windows and ALL three test splits!

### Step 1: Causal Ablation Arms (ALL 100% ZERO Extra Bytes, ZERO Extra FLOPs!)
Reuse Strike 14's exact bit-faithful `scales_f16` expansion and fast per-window Gram-matrix LOO-CV solver (note: with 64 windows, group them into `8` macro-folds of 8 windows each for fast exact 8-fold CV!).
1. **Baseline A (Original):** Unmodified `Dory-2.0-4B-SphereMap-v4-LUT4` (exact match to Strike 14).
2. **Baseline S14 (Strike 14 Arm 3):** `T=2,048` single-offset WikiText-2 Multi-Band Group Cascade (exact reproduction or imported reference).
3. **Arm 1 (`Diverse-16K` Full Multi-Band Group Cascade):** Same Multi-Band Per-Group FP16-Folded Cascade across all 231 projections + 4-pass joint recurrent cavity, calibrated on `T = 16,384` diverse/spaced tokens (8 macro-folds, zero GSM8K/ARC exposure!).
4. **Arm 2 (`Diverse-16K` Regularized-Down / Variance-Aware Multi-Band):** Same as Arm 1, EXCEPT include **per-group empirical-Bayes shrinkage** (shrinkage proportional to `1 / (effective_tokens_per_group)` or stronger penalty grid for `192`-group `down_proj` vs `48`-group projections, plus checking whether excluding `down_proj` group freedom — scalar-only on `down_proj`, full per-group on the 48-group projections! — improves OOD generalization!). Pick the best regularization strictly via calibration 8-fold CV (ZERO test leakage!).
5. **Arm 3 (Arm 1 or Arm 2 + Zero-FLOP Final `model.norm.weight` KL-Optimal Fold):** Taking whichever of Arm 1 / Arm 2 wins on calibration CV, fold a clean scalar + regularized diagonal gain directly into `model.norm.weight` (minimizing held-out calibration-fold forward KL + NLL — **ZERO extra bytes, ZERO extra FLOPs, NO additive bias**!). Also report a pure **1-scalar temperature** fold (`model.norm.weight *= s_opt`, 1 single scalar!) so we can separate logit-temperature restoration from per-channel readout correction!
6. **Arm 4 (Matched Permuted-Group Null):** Take the winning Arm's per-group updates $\delta g_{c,b}$ and permute within each layer (seed `15005`, verifying exact sorted multiset equality before FP16 rounding). MUST degrade KL vs Baseline A on ALL 3 splits!
7. **BONUS Diagnostic (on calibration + held-out):** Compare exact **4-pass Layer-38 RMSE**, **greedy generation exact-match / token agreement on GSM8K + ARC**, and **per-window win counts (out of 8)** across all 3 splits!

## Preregistered Promotion Kill Gates (ALL 4 MUST PASS for `PROMOTE` & Disk Staging)
- **K-1 (Decisive 3-Split Fidelity Win):** Winning zero-FLOP candidate achieves:
  - **`>= 20.0%` OOD KL reduction on GSM8K** (`<= 0.031545`) AND **`>= 15.0%` OOD KL reduction on ARC-Challenge** (`<= 0.027049`) AND **`>= 30.0%` ID KL reduction on WikiText-2** (`<= 0.036365`),
  - Improves KL on **8/8 held-out windows** on ALL 3 splits (`24/24` windows!),
  - Strictly beats Baseline A on **Top-1 agreement with BF16 teacher on ALL 3 splits**,
  - **PPL Criterion (Honest BF16-Anchored):** Beats Baseline A on PPL across ALL 3 splits (`WikiText-2 < 21.0163`, `GSM8K < 5.1309`, `ARC < 9.3441`), **OR** if `PPL(BF16)` itself exceeds Baseline A on an OOD split, strictly reduces `|PPL - PPL(BF16)|` on that split while beating Baseline A on every split where `PPL(BF16) < PPL(A)`!
  - Permuted-Group Null (Arm 4) is strictly worse than Baseline A on KL across ALL 3 splits.
- **K-2 (Causal Mechanism):** `Diverse-16K` calibration strictly improves OOD generalization (both GSM8K KL and ARC KL) over Strike 14's `T=2,048` Arm 3 (`< 0.032861` GSM8K KL and `< 0.027142` ARC KL) with zero GSM8K/ARC calibration leakage.
- **K-3 (True Zero-Overhead & Bit-Exact Disk Reload):** **0 extra bytes** (identical safetensors tensor names, shapes, dtypes), **<= 1.0% median paired decode speed change** (4 alternating pairs, 8 warmup + 64 timed tokens + real NVML `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`), AND **exact bit-for-bit reload invariance (`max_logit_diff == 0.0`!)** on ALL 3 splits when reloading the staged disk checkpoint from `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/`!
- **K-4 (Verification & Prose Hygiene):** Unit tests pass in all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare `assert`s). `deliverable/README.md` + final report pass `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` (`0` fails, `0` warns) with zero internal IDs. `deliverable/SHA256SUMS` 100% OK (and staged HF `SHA256SUMS` 100% OK if `PROMOTE`).

## Required Outputs
1. Clean self-contained code + results + `README.md` + `SHA256SUMS` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike15_diverse_multiband/deliverable/`.
2. Concise verdict report (`<= 65` lines) at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike15_diverse_multiband/ASTRA_GPU_STRIKE15_REPORT.md` including: Verdict (`PROMOTE` or `NO_RELEASE`), **exact BF16 teacher PPL/entropy table**, full scorecard table across all 3 splits (`WikiText-2`, `GSM8K`, `ARC-Challenge`), kill-gate table (`K-1..K-4`), 4-pass cavity RMSE, paired CUDA-event speed + NVML energy table, and staged HF path (if `PROMOTE`).
