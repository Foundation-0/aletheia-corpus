# CDQI 1M R2 (Equal-Fit OOD Showdown + Per-Step Grokking Curves + 32-Query Key-ID-Free PCA WD-CSD) on RTX 3080

## Context from R1 (`FINDINGS_CDQI_1M_GPU.md`)
In R1 (`schema cdqi-1m-v1`, 1,536 steps = 3.15M tokens, 2 seeds `370, 371`), **CDQI** converged cleanly (`0.809/0.803` macro@128 = `99.6%` of the non-state ceiling `0.8125`, `0.809/0.772` at `16×` OOD `L=2048`, `98%/85%` overwrite vs `16%/28.5%` `no_csot`, `0` ANE Q15.16 stress overflows vs `90–304` `down_proj` overflows in all baselines!), while ALL THREE baselines (`llama_rope`, `alibi`, `qwen4_hd`) and `no_delay` stayed at chance loss (`2.35–2.83`), honestly tripping the `baseline_fit` KILL gate.

Also notice the exact algebraic ceiling from R1: the `state` task is `0.25` chance across all 5-layer linear-decay/attention arms (`O(L)` noncommutative composition), so full 4-task macro ceiling is `(1+1+1+0.25)/4 = 0.8125`, whereas **`non_state_macro` (mean of `recall`, `induction`, `overwrite`) has true ceiling `1.00`**!

## R2 Scientific Goal (Close Every Single R1 Confound Honestly!)
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/arch_genesis_v4_gpu_scale/` (keep all R1 files untouched; write R2 scripts/outputs to `gpu_run_r2/` and `FINDINGS_CDQI_1M_R2.md`).

### Step 1: Fast LR & Compute-to-Fit Calibration (1 Seed Pilot, <90s)
First inspect `cdqi_1m_protocol.py` and `cdqi_1m_models.py` to verify why `llama_rope`, `alibi`, `qwen4_hd`, and `no_delay` didn't grok in 1,536 steps (check LR, warmup, weight decay, batch size, curriculum/seq_len, gradient norm).
- Run a quick diagnostic (e.g., testing higher LR or longer step budget up to `6,144` steps with early-stop when `non_state_macro@128 >= 0.90`) on `llama_rope` to verify what optimizer/step setting actually converges standard Transformers to **`non_state_macro@128 >= 0.90`**!
- **Critical fairness rule:** Give every baseline its BEST converged LR/step budget (up to e.g. `8,192` steps, early-stopping once `non_state_macro@128 >= 0.90` on 2 consecutive evals!) so the OOD comparison at `L = 512, 1024, 2048` is **strictly architecture-at-equal-fit** (NOT under-trained baselines!). Also record exact `steps_to_90pct` and `tokens_to_90pct` for every arm so we separately report the **exact data-efficiency / trainability multiplier**!

### Step 2: Full R2 Run on RTX 3080 (2 Seeds `370, 371` Across All 6 Arms)
Wrap ALL GPU execution with:
`python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1200 -- ...`
using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `PYTHONDONTWRITEBYTECODE=1`, `HF_HUB_OFFLINE=1`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`.

For ALL 6 arms (`llama_rope`, `alibi`, `qwen4_hd`, `cdqi`, `no_csot`, `no_delay`) × 2 seeds (`370, 371`):
1. **Full Per-Step Loss & Eval Trajectories:** Save complete per-step loss trajectories (`step, loss, grad_norm, non_state_macro_128, recall_128, induction_128, overwrite_128, state_128`) in `gpu_run_r2/` JSONL!
2. **Equal-Fit Gate:** Require EVERY primary baseline (`llama_rope`, `alibi`, `qwen4_hd`) to reach **`non_state_macro@128 >= 0.90`** (if any baseline STILL fails to reach `0.90` even at 8,192 steps with tuned LR, document its exact trajectory honestly and keep the gate fail-closed!).
3. **OOD Extrapolation Showdown (`L = 128, 512, 1024, 2048`):** Report exact per-task (`recall`, `induction`, `overwrite`, `state`) and `non_state_macro` accuracy for every converged arm + shuffled-null check!
4. **Key-ID-Free PCA `WD-CSD` Over `>= 32` Held-Out Queries (Matching `holosphere#32` Protocol!):**
   - Replace R1's 1-query 1-D coordinate sort with **key-ID-free top-1/top-2 PCA projection clustering** (computed strictly from keys without token/task metadata!) evaluated across **`32` independent queries** at `L = 1024` and `L = 4096` for converged `cdqi` vs converged baselines!
   - Verify with exact dyadic rational verifier (`0` bound violations, `same_argmax == True`, max logit err, exact pruning rate `%`, AND honest wall-time speedup ratio — never claim a latency win if Python overhead makes it `< 1×`!).
5. **ANE Q15.16 Stress-Overflow & `W4-H64` / `IH-4` PTQ Check on Converged Arms:**
   - Re-verify whether converged baselines STILL suffer massive `down_proj` Q15.16 stress overflows (`90–304` rows in R1) while converged `cdqi` stays `0/0/0`!
   - Re-verify `W4-H64` and `IH-4` PTQ drop at `L=1024, 2048` on converged `cdqi` vs converged baselines!
6. **Real NVML Telemetry & Hygiene:**
   - Record `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `peak_vram_mib`, `POST_EXIT_VRAM_MIB < 50`, `WEIGHTS=0` in `expedition/` (do not save giant checkpoints in `expedition/` — store any `.pt` under `/tmp` or delete after evaluation, keeping only compact JSON receipts & verifiers!).
   - Run 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s) on the R2 validator/replay script over the saved JSON receipts!

### Step 3: Write `FINDINGS_CDQI_1M_R2.md` (`<=35` lines)
Report with brutal scientific honesty:
- Overall R2 verdict (`PASS` vs `PARTIAL` vs `KILL`, exact gate scorecard)
- Convergence / grokking table (`steps_to_90pct`, `tokens_to_90pct`, final `non_state_macro@128`)
- Equal-fit OOD showdown table (`L = 128, 512, 1024, 2048` per task + `non_state_macro` across all converged arms, both seeds)
- 32-query Key-ID-free PCA `WD-CSD` exact pruning & zero-violation certificate
- ANE Q15.16 stress overflow & W4-H64/IH-4 PTQ comparison on equal-fit models
- Real NVML telemetry, `POST_EXIT_VRAM_MIB`, and `3× R4` validator SHA-256.
