# LPI-420 Blueprint D — CPU Scaffold & Preregistration: `Qwen2.5-1.5B-Instruct` Vanilla 22-Layer Discrete Backbone Pruning + Zero-Overhead Folded Residual Gains via `enuminous/RSI`

## Scientific Motivation (Direct Result of Blueprints B / A1 / C / A2 Why-Peels)
- Blueprint A2 v1.1 proved `enuminous/RSI` clears Post156 Zoo (`TURTLE = 0.2299 / 0.1981`, `3/3`, `supported`, `accepted`) against `uniform` in 32D, while `SOP27_WHY_PEEL_LPI420_A2_V1_1.md` proved a **true bedrock ceiling (`T4`)** at the 32-coordinate linear-readout layer because gradient descent (`grad_T`) already dominates linear final layers.
- **Blueprint D moves `enuminous/RSI` to a genuinely non-differentiable, model-level combinatorial problem where gradient descent CANNOT operate directly, and exports a 100% vanilla, smaller, faster Hugging Face `Qwen2ForCausalLM` (`trust_remote_code=False`!)**:
  1. **Base model:** Apache-2.0 `Qwen/Qwen2.5-1.5B-Instruct` (`28` Transformer layers, `1.54B` params, rev `989aa7980e4cf806f80c7fef2b1adb7bc71aa306`, raw byte SHA-256 `dd924a11b4c220f385b51ffa522daea7c9f3d850e31b162bb5661df483c6d3ee`, Xet object ID `46ea4ba5786759efecf127c64dee654df39a3f02fdeaafc67734a06574619467`).
  2. **Discrete Layer Pruning (`28 -> 22` layers):** Pin input layer `0` and output layer `27`; prune **exactly `6` of the `26` interior layers `L1..L26`** (`\binom{26}{6} = 230,230` discrete subsets!). Every pruned candidate has the **EXACT SAME** architecture (`num_hidden_layers = 22`), `-21.4%` layer depth, `-21.4%` KV-cache, `-18.2%` total parameters (`1.54B -> ~1.26B`), and identical FLOPs!
  3. **Zero-Overhead Folded Residual Gains (`44` discrete gains `(alpha_l, beta_l)` on the 22 surviving layers):**
     - Verify directly from `Qwen2.5-1.5B-Instruct`'s `config.json` / safetensors header that `self_attn.o_proj` and `mlp.down_proj` have **NO bias** (`bias=False`).
     - Therefore multiplying the attention residual output by `alpha_l` folds **EXACTLY** into `o_proj.weight *= alpha_l`, and multiplying the MLP residual output by `beta_l` folds **EXACTLY** into `down_proj.weight *= beta_l`, with **ZERO extra parameters, ZERO extra FLOPs, and ZERO custom modeling code!**
     - Grid for folded residual gains: `g in {0.80, 0.90, 1.00, 1.10, 1.20}` (tight, symmetric, variance-compensating around `1.00`; verify exact `0.0` or `<= 1e-5` parity between runtime-scaled 22L forward pass and exported folded-weight vanilla `Qwen2ForCausalLM`!).
  4. **Strict Unconfounded Decomposition & Strong Real SOTA Baselines (All at exact `22` layers!):**
     - **`teacher_28l`:** Intact 28-layer BF16 `Qwen2.5-1.5B-Instruct` reference (provides forward KL reference + NLL + baseline `tok/s` + baseline NVML `J/tok`).
     - **`shortgpt_22l` (SOTA Zero-Shot Heuristic Baseline):** Compute Block Influence `BI_l = 1 - E[cos(h_{l-1}, h_l)]` on calibration rows (Men et al. 2024 `ShortGPT`), drop the 6 interior layers with lowest `BI_l`, `alpha = beta = 1.0`.
     - **`l2_norm_22l` (Secondary Heuristic Baseline):** Compute mean relative residual update norm `E[||h_l - h_{l-1}|| / (||h_{l-1}|| + 1e-8)]` on calibration rows, drop the 6 interior layers with smallest relative update, `alpha = beta = 1.0`.
     - **`uniform_22l` (Matched-Budget Random Search Baseline, 5 paired PCG64 seeds!):** Same exact proposal budget as `rsi_full_22l`:
       - Phase 1 (Mask search): `64` proposals drawing fresh random 6-of-26 dropped layer sets (evaluating exact calibration objective, strict improvement acceptance).
       - Phase 2 (Gain search on best Phase-1 mask): `64` proposals drawing fresh random 44-dim gain vectors in `{0.80, 0.90, 1.00, 1.10, 1.20}^44`.
       - Total = `128` proposals per seed (5 paired seeds).
     - **`rsi_mask_22l` (Unconfounded Pure-Pruning Arm, `alpha = beta = 1.0`, 5 paired seeds + deterministic `rsi_mask_det`):**
       - Uses Matthew Chenoweth Wright's `enuminous/RSI` (`a306a7b14051dbb2e2cb6b2c0077c185e070bad8`, MIT license) single-coordinate discrete mutation: starting from `shortgpt_22l` (wait — let's test **BOTH** starting cleanly from the same initial random mask per seed as `uniform_22l` for a 100% apples-to-apples random-start comparison, AND deterministic `rsi_det_22l` starting from `shortgpt_22l` with deterministic 1-swap / 1-gain sweep!!).
       - **Exact Apples-to-Apples 5-Seed Design:**
         - Each paired seed `s in {0, 1, 2, 3, 4}` starts from the **same** initial 6-of-26 mask (seed 0 starts from `shortgpt_22l`? NO — keep all 5 paired seeds completely unbiased by starting BOTH `rsi_22l[s]` and `uniform_22l[s]` from the **exact same random 6-of-26 mask `M_0[s]`**! That way `rsi_22l` vs `uniform_22l` has ZERO head-start bias!).
         - `rsi_mask_22l[s]` runs **64 single-swap proposals** `(swap 1 dropped interior layer <-> 1 kept interior layer)` via `enuminous/RSI` strict-improvement updates (`alpha = beta = 1.0`).
         - `rsi_full_22l[s]` continues from `rsi_mask_22l[s]`'s winning 22-layer mask for **64 single-coordinate folded-gain proposals** (`1` of `44` `(alpha_l, beta_l)` coordinates mutated per step in `{0.80, 0.90, 1.00, 1.10, 1.20}`).
         - **`rsi_det_22l` (Pinned Deployable Vanilla Hugging Face Model!):** Deterministic 2-phase `enuminous/RSI` starting from `shortgpt_22l`:
           - Phase 1 (Mask): `64` deterministic 1-swap trials (ordered by ShortGPT BI proximity / deterministic cycle, committing strict improvements) -> yields `rsi_mask_det_22l` (also scored separately so we isolate mask-only vs mask+gains on the deployable model too!).
           - Phase 2 (Folded Gains): `88` deterministic 1-coordinate sweeps (`44` gains, trying `-0.10` / `+0.10` / grid step in deterministic index order, committing strict improvements) -> yields `rsi_det_22l`, exported directly as a **100% vanilla `Qwen2ForCausalLM` (`num_hidden_layers=22`) Hugging Face checkpoint** under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-22l/model_rsi_det_22l/`!
     - **`greedy_22l` (Diagnostic Sequential Greedy Baseline, `141` evals, `alpha = beta = 1.0`):** Included cleanly as a deterministic reference arm (`26+25+24+23+22+21 = 141` evals dropping 1 layer at a time) so we know honestly whether `rsi_det_22l` (at `64+88=152` total evals, or `rsi_mask_det_22l` at `64` evals!) matches or beats sequential greedy!

## Critical Objective Design (Avoiding Blueprint C's KL-vs-NLL Trap!)
- Remember Blueprint C's lesson (`SOP27_WHY_PEEL_LPI420_C_V1_1.md`): optimizing pure forward KL while gating on NLL caused NLL regressions near teacher NLL.
- Here we optimize a **composite calibration loss** on **64 WikiText-2 calibration windows** (`seqlen = 128`, `8,192` tokens, disjoint from all held-out studies!):
  `L_cal(m, g) = 0.5 * KL(p_teacher || p_pruned) + 0.5 * NLL(p_pruned, y_true)` (token-weighted nats).
  - Both KL and NLL are smooth, scale-matched (nats/token), and directly aligned with held-out KL + NLL!
  - Check exact forward-pass timing budget: `64` sequences × `128` tokens (batch 8 or 16) on `Qwen2.5-1.5B` (22 layers BF16) takes ~`0.25–0.45 s` per proposal on RTX 3080 Laptop GPU:
    - `5` seeds × `128` (`rsi`) + `5` seeds × `128` (`uniform`) + `152` (`rsi_det`) + `141` (`greedy`) = `1,573` evals!
    - **CHECK TIMING BUDGET CAREFULLY!** `1,573 × 0.4 s = 629 s` (~10.5 min) if `64` seqs take `0.4 s`, OR `1,573 × 0.8 s = 1,258 s` (~21 min) if `0.8 s`!
    - To stay safely well inside the `2,100 s` guard with huge margin (`< 12 min` total!), use **32 WikiText-2 calibration windows (`4,096` tokens, seqlen `128`, batch `16` = just 2 forward batches per proposal!!)** OR **`4` paired seeds** (`4 × 96` + `4 × 96` + `141` + `152` = `1,061` evals × `~0.25 s` = `~4.5 min`!).
    - Wait: keep **5 paired seeds** (`5 × 96` RSI = `48` mask + `48` gain, `5 × 96` uniform = `48` mask + `48` gain, `64 + 88 = 152` `rsi_det`, `141` `greedy` -> `1,253` evals) on **32 WikiText-2 calibration windows (`4,096` tokens, batch `16` = 2 batches/eval, `~0.20–0.30 s`/eval -> `~5 min` search!)** — AND benchmark exact memory/shape/speed estimates cleanly in the scaffold report! (Also verify zero-cache `use_cache=False`, `torch.inference_mode()`, BF16 weights, precomputed BF16/FP16 teacher top-k or exact teacher logprobs on the 32 cal windows — wait: `32 × 128 × 151936 × 2B = 1.24 GiB`! To keep VRAM `<= 5.0 GiB` total, compute teacher logits once in CPU RAM or chunked per batch of 16 (`622 MiB` FP16 on GPU, or store teacher `p_teacher` on CPU and stream 2 batches of 16 -> `<= 4.2 GiB` peak VRAM!! Compute exact VRAM budget in the scaffold!).)

## Fresh Untouched Held-Out Partitions (Zero Leakage!)
- Inspect all prior Blueprint B, A1, C, A2 locked partition manifests (`stage1.json`, `stage1_a.json`, `stage1_c.json`, `stage1_a2.json`) AND local cached datasets under `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/`.
- Lock **3 disjoint held-out studies (`96` fresh untouched rows per study = `288` total held-out windows, `seqlen = 128` tokens or exact `128`-token tokenized windows — check exact token count!)** with **ZERO 64-byte overlap** against `WT_cal ∪ B ∪ A1 ∪ C ∪ A2` and zero overlap between each other!
  - Use `GSM8K`, `ARC-Challenge` (validation/train remainder if test is exhausted; clearly document split provenance!), and `C4 en` — OR if any of those has `< 96` non-overlapping rows left, document exact remaining eligible count and use clean cached alternative (preferring `GSM8K`, `ARC-Challenge`, `C4 en` if all 3 have `>= 96` fresh non-overlapping rows!).
- **Primary Evaluation Metrics on Held-Out Studies:**
  - Composite held-out loss `L_eval = 0.5 * KL(p_teacher || p_pruned) + 0.5 * NLL(p_pruned, y_true)` (token-weighted per row, equal row weight per study), PLUS separate reporting of exact **held-out forward KL** AND **held-out NLL**!
  - **Real Measured Inference Speedup & Efficiency (on RTX 3080 Laptop GPU):**
    - Measure `teacher_28l` vs exported vanilla `model_rsi_det_22l` (loaded via `AutoModelForCausalLM.from_pretrained(..., trust_remote_code=False)`!) for BOTH prefill (`B=4, seq=128`) and cached 1-token autoregressive decode (`128` tokens, `use_cache=True`), plus parameter count, disk `.safetensors` size, KV-cache size, and peak VRAM!
    - Also run **real Post156 Zoo (`CAT`, `TURTLE`, lineage)** from the pinned `enuminous/efmw` codebase (`12907c58c851b70be7a4d9c62547b9feacfb6bfe`) on negative `L_eval` (utility = `-L_eval`), contrasting `rsi_det_22l` (and `rsi_full_22l` 5-seed mean) against `shortgpt_22l` AND against `uniform_22l`!

## Preregistered Promotion & Kill Gates (All-Gates Rule — Strict, Honest, Zero Post-Hoc Edits)
For **`PROMOTE_TO_STAGE2`** (opening cross-family blinded audit & public Hugging Face release of `model_rsi_det_22l`), ALL of the following MUST hold for **`rsi_det_22l`** (deployable vanilla HF model) AND **`rsi_full_22l`** (5-seed mean):
1. **Beat `shortgpt_22l` (SOTA heuristic):**
   - Macro `ΔL_eval = L_shortgpt - L_rsi >= +0.05` nats (at least `0.05` nats improvement in composite KL/NLL — huge, unmistakable real gain!).
   - Positive `ΔL_eval`, positive `ΔKL`, AND positive `ΔNLL` (`NLL_rsi < NLL_shortgpt`) on **ALL 3 studies (`3/3`)**, with sorted index `[49]` of `2,000` paired PCG64 row-bootstrap `ΔL_eval` resamples `> 0` on **ALL 3 studies (`3/3`)**.
2. **Beat `uniform_22l` (Matched-Budget Random Search):**
   - Macro `ΔL_eval = L_uniform - L_rsi >= +0.02` nats.
   - Positive `ΔL_eval`, positive `ΔKL`, AND positive `ΔNLL` on **ALL 3 studies (`3/3`)**, with sorted index `[49]` of `2,000` paired row-bootstrap `ΔL_eval` resamples `> 0` on **ALL 3 studies (`3/3`)**.
   - At least `4/5` paired RSI seeds beat their paired uniform seed on held-out macro `L_eval` (AND at least `4/5` beat `shortgpt_22l`).
3. **Beat `l2_norm_22l` (Secondary Heuristic):** Positive macro `ΔL_eval`, `ΔKL`, `ΔNLL` on **ALL 3 studies (`3/3`)**.
4. **Post156 Zoo (`enuminous/efmw` `12907c58...`):**
   - `TURTLE >= 0.18`, `3/3` applicable positive lineages, `0` vetoes, label `supported`, lineage status `accepted` against **BOTH `shortgpt_22l` AND `uniform_22l`**!
5. **Real Speedup, Deployability & Cold Reload:**
   - Exported `model_rsi_det_22l` loads cleanly in a fresh subprocess with vanilla `AutoModelForCausalLM.from_pretrained(..., trust_remote_code=False)` (`num_hidden_layers == 22`), cold-reload `max_abs_logit_diff <= 1e-4` (BF16/FP32 folded parity; document exact float!).
   - Real measured GPU forward/decode speedup `>= 1.15x` (i.e. `>= 15%` faster wall-clock) over `teacher_28l` AND parameter reduction `>= 15%`.
   - Finite state, `0` 64-byte overlap across all partitions, peak PyTorch reserved VRAM `<= 6.5 GiB`, elapsed time `< 2,100 s`, `WEIGHTS=0` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.
- **Diagnostic (reported transparently, non-gating):** Exact comparison of `rsi_mask_det_22l` (`α=β=1`) vs `rsi_det_22l` (isolating pruning vs folded gains!), AND exact comparison of `rsi_det_22l` vs `greedy_22l` (`141` evals)!

## Mandatory CPU-Only Scaffold Deliverables & Systemic Checks (Learned from B/C/A2!)
Create directory `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_d/` containing:
1. `stage1_d.json` — Complete preregistered configuration (model pins with BOTH raw byte `weight_sha256` AND `xet_blob_id`, all dataset/partition hashes, zero-overlap receipt, seed schedule, grids, gates, external output root `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-22l/`).
2. `pilot_d_stage1.py` — Clean, self-contained runner supporting `--dry-run` (strictly NumPy/CPU-only, ZERO `torch` import in dry-run, `< 500 MiB` RSS, `< 10 s`!) AND `--stage1` (GPU execution, strictly guarded with `verify_base(full=True)` BEFORE CUDA init, exact `>= 7 GiB` single GPU check logging actual device name, **file-based JSON IPC** for any child workers so library stdout can NEVER trigger `JSONDecodeError`, zero bare `assert`s!).
3. `zoo_replay_d.py` — Independent offline CPU Post156 Zoo verifier supporting `--fixtures` AND `--measured` (exact pinned `enuminous/efmw` `CAT`/`TURTLE`/lineage code).
4. `RSI_LICENSE.txt` & `QWEN_LICENSE.txt` (copied/verified from cached model & `enuminous/RSI` MIT license) + `NOTICES.md`.
5. **SYSTEMIC STATIC + BRANCH AUDIT (`checks/ast_audit.json`):**
   - Run an AST verifier across EVERY function in `pilot_d_stage1.py` and `zoo_replay_d.py` (including every CUDA-only function!) proving: `0` unresolved `Name` loads, `0` internal call signature mismatches, `0` bare `assert`s, `0` `json.loads(subprocess.check_output(...))` stdout hazards!
   - Verify `verify_base(full=True)` runs identically in `--dry-run` and `--stage1`, AND pass a CPU negative control (corrupted raw SHA-256 rejected with Torch absent!).
   - Verify exact folding math (`o_proj` and `down_proj` bias-free in `Qwen2.5-1.5B-Instruct` safetensors header, and synthetic NumPy folding check `max_abs_diff <= 1e-6`)!
6. **R4 3-Flag Parity (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`):**
   - Run `pilot_d_stage1.py --dry-run` AND `zoo_replay_d.py --fixtures` in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm byte-identical SHA-256 3/3 PASS!
7. Freeze `SHA256SUMS_D` (`sha256sum -c SHA256SUMS_D` PASS 100%). Do NOT modify `verification/AUDIT_LOG.md` yet (leave the pending preregistration line in the report for the GPU launch step) and do NOT touch CUDA (`CUDA_VISIBLE_DEVICES=""` throughout!). Verify `WEIGHTS=0` new files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.
8. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_d/BLUEPRINT_D_SCAFFOLD_REPORT.md` starting on line 1 with:
   `# STATUS: READY_FOR_STAGE1_GPU`
   including exact SHA-256 table, partition table (`0` 64-byte overlap across ALL partitions), VRAM & wall-time budget calculation, AST audit receipt, R4 3/3 receipt, exact future GPU launch command, and pending `AUDIT_LOG.md` preregistration line.
